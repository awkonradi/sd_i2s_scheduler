/*
 * sd_i2s_scheduler  (revised main.c)
 *
 * ESP32-S3 DevKitC-1 + MAX98357A I2S DAC/amp + SPI microSD
 *
 * Features:
 *  - SoftAP + HTTP API to manage PCM files on SD card (upload/list/delete)
 *  - Manual time set (epoch seconds) using settimeofday()
 *  - Playback schedule:
 *      - start time (HH:MM)
 *      - end time   (HH:MM)
 *      - interval   (seconds)
 *    Between start and end (inclusive window), plays PCM files from SD root
 *    in a loop, waiting interval seconds between plays.
 *
 * Assumptions about PCM:
 *  - mono
 *  - signed 16-bit little endian (s16le)
 *  - 16 kHz sample rate
 *  The player duplicates mono to stereo for I2S Philips mode.
 *
 * Wiring:
 *  MAX98357A:
 *    GPIO17 -> BCLK
 *    GPIO18 -> LRC/WS
 *    GPIO16 -> DIN
 *    5V     -> SD (amp enable)
 *  microSD (SPI):
 *    CLK  -> GPIO12
 *    MOSI -> GPIO11
 *    MISO -> GPIO13
 *    CS   -> GPIO10
 */

#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>
#include <time.h>
#include <sys/time.h>
#include <errno.h>

#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "freertos/semphr.h"
#include "freertos/event_groups.h"

#include "esp_log.h"
#include "esp_err.h"
#include "esp_check.h"
#include "esp_system.h"
#include "esp_rom_crc.h"

#include "nvs_flash.h"
#include "nvs.h"

#include "esp_netif.h"
#include "esp_event.h"
#include "esp_wifi.h"
#include "esp_http_server.h"

#include "driver/spi_master.h"
#include "sdmmc_cmd.h"
#include "esp_vfs_fat.h"

#include "driver/i2s_std.h"

// ===================== Pin wiring =====================
#define PIN_NUM_CS    GPIO_NUM_10
#define PIN_NUM_MOSI  GPIO_NUM_11
#define PIN_NUM_CLK   GPIO_NUM_12
#define PIN_NUM_MISO  GPIO_NUM_13

#define I2S_BCLK_IO   GPIO_NUM_17
#define I2S_WS_IO     GPIO_NUM_18
#define I2S_DOUT_IO   GPIO_NUM_16

// ===================== Wi-Fi SoftAP =====================
#define WIFI_AP_SSID       "ESP32awk"
#define WIFI_AP_PASS       "Eisabel12@#"
#define WIFI_AP_MAX_CONN   1
#define WIFI_AP_CHANNEL    1

static const char *TAG = "sd_i2s_sched";
static const char *MOUNT_POINT = "/sdcard";

// ===================== Audio format =====================
#define AUDIO_SAMPLE_RATE_HZ     (16000)
#define AUDIO_FRAMES_PER_BUF     (256)   // stereo frames per write

// Volume control (simple scalar)
#define VOL_MIN (0)
#define VOL_MAX (100)

// ===================== NVS keys =====================
#define NVS_NAMESPACE "sched"
#define KEY_VOL       "vol"
#define KEY_START_MIN "st_min"   // minutes since midnight [0..1439]
#define KEY_END_MIN   "en_min"   // minutes since midnight [0..1439]
#define KEY_INTERVAL  "ival"     // seconds [1..86400]

// ===================== Globals =====================
static sdmmc_card_t *g_card = NULL;
static SemaphoreHandle_t g_sd_mutex = NULL;
static bool g_sd_mounted = false;

static i2s_chan_handle_t g_tx_chan = NULL;
static SemaphoreHandle_t g_play_mutex = NULL;   // prevents overlapping plays

static volatile int g_volume_percent = 60;      // 0..100

typedef struct {
    int start_min;      // minutes since midnight
    int end_min;        // minutes since midnight
    int interval_sec;   // seconds
} schedule_cfg_t;

static schedule_cfg_t g_sched = {
    .start_min = 8 * 60,     // default 08:00
    .end_min = 20 * 60,      // default 20:00
    .interval_sec = 60,      // default 60 s
};

static EventGroupHandle_t g_cfg_evt = NULL;
#define EVT_SCHED_UPDATED (1 << 0)

// ===================== Helpers =====================
static esp_err_t sd_lock(TickType_t ticks)
{
    if (!g_sd_mutex) return ESP_ERR_INVALID_STATE;
    if (xSemaphoreTake(g_sd_mutex, ticks) != pdTRUE) return ESP_ERR_TIMEOUT;
    return ESP_OK;
}
static void sd_unlock(void)
{
    if (g_sd_mutex) xSemaphoreGive(g_sd_mutex);
}

static void json_escape_and_print(char *dst, size_t dst_len, const char *src)
{
    size_t j = 0;
    for (size_t i = 0; src[i] && j + 2 < dst_len; i++) {
        unsigned char c = (unsigned char)src[i];
        if (c == '"' || c == '\\') {
            dst[j++] = '\\';
            dst[j++] = (char)c;
        } else if (c < 0x20) {
            dst[j++] = ' ';
        } else {
            dst[j++] = (char)c;
        }
    }
    dst[j] = 0;
}

static bool is_safe_filename(const char *name)
{
    // Reject empty, path separators, traversal, and weird chars.
    // Allow: A-Z a-z 0-9 _ - . (and keep it short)
    if (!name || !name[0]) return false;
    if (strlen(name) > 64) return false;
    if (strstr(name, "..")) return false;
    for (const char *p = name; *p; p++) {
        char c = *p;
        if (c == '/' || c == '\\') return false;
        if (!(isalnum((unsigned char)c) || c == '_' || c == '-' || c == '.')) return false;
    }
    return true;
}

static void make_path(char *out, size_t out_len, const char *filename)
{
    snprintf(out, out_len, "%s/%s", MOUNT_POINT, filename);
}
static void make_part_path(char *out, size_t out_len, const char *filename)
{
    snprintf(out, out_len, "%s/%s.part", MOUNT_POINT, filename);
}

static const char *http_status_for_code(int code)
{
    switch (code) {
        case 200: return "200 OK";
        case 400: return "400 Bad Request";
        case 404: return "404 Not Found";
        case 500: return "500 Internal Server Error";
        default:  return "200 OK";
    }
}

/*
 * IMPORTANT:
 * Always set Connection: close for our simple API responses.
 * This prevents many curl/Windows behaviors from showing "connection reset"
 * when the server closes quickly or the client expects keep-alive semantics.
 */
static esp_err_t send_json(httpd_req_t *req, int code, const char *json)
{
    httpd_resp_set_type(req, "application/json");
    httpd_resp_set_status(req, http_status_for_code(code));
    httpd_resp_set_hdr(req, "Connection", "close");
    // Don't propagate a send failure in a way that can destabilize handlers.
    esp_err_t err = httpd_resp_send(req, json, HTTPD_RESP_USE_STRLEN);
    if (err != ESP_OK) {
        ESP_LOGW(TAG, "httpd_resp_send failed: %s", esp_err_to_name(err));
        // We still return ESP_OK so the server doesn't try to do more with this req.
        return ESP_OK;
    }
    return ESP_OK;
}

static bool get_query_param(httpd_req_t *req, const char *key, char *out, size_t out_len)
{
    char qs[192];
    if (httpd_req_get_url_query_str(req, qs, sizeof(qs)) != ESP_OK) return false;
    if (httpd_query_key_value(qs, key, out, out_len) != ESP_OK) return false;
    return true;
}

static bool ends_with_ci(const char *s, const char *suffix)
{
    size_t sl = strlen(s), su = strlen(suffix);
    if (sl < su) return false;
    s += (sl - su);
    for (size_t i = 0; i < su; i++) {
        if (tolower((unsigned char)s[i]) != tolower((unsigned char)suffix[i])) return false;
    }
    return true;
}

static int clamp_int(int v, int lo, int hi)
{
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static bool parse_hhmm(const char *s, int *out_minutes)
{
    // Accept "HH:MM" (00-23, 00-59)
    if (!s || strlen(s) < 4) return false;
    int hh = -1, mm = -1;
    if (sscanf(s, "%d:%d", &hh, &mm) != 2) return false;
    if (hh < 0 || hh > 23 || mm < 0 || mm > 59) return false;
    *out_minutes = hh * 60 + mm;
    return true;
}

static void minutes_to_hhmm(int minutes, char out[6])
{
    minutes = (minutes % 1440 + 1440) % 1440;
    int hh = minutes / 60;
    int mm = minutes % 60;
    snprintf(out, 6, "%02d:%02d", hh, mm);
}

static int minutes_since_midnight_local(void)
{
    time_t now = time(NULL);
    struct tm t;
    localtime_r(&now, &t);
    return t.tm_hour * 60 + t.tm_min;
}

static int64_t epoch_now(void)
{
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return (int64_t)tv.tv_sec;
}

// ===================== NVS persistence =====================
static void nvs_load_config(void)
{
    nvs_handle_t h;
    esp_err_t err = nvs_open(NVS_NAMESPACE, NVS_READONLY, &h);
    if (err != ESP_OK) {
        ESP_LOGW(TAG, "NVS open (RO) failed: %s (using defaults)", esp_err_to_name(err));
        return;
    }

    int32_t v = 0;
    if (nvs_get_i32(h, KEY_VOL, &v) == ESP_OK) {
        g_volume_percent = clamp_int((int)v, VOL_MIN, VOL_MAX);
    }
    if (nvs_get_i32(h, KEY_START_MIN, &v) == ESP_OK) {
        g_sched.start_min = clamp_int((int)v, 0, 1439);
    }
    if (nvs_get_i32(h, KEY_END_MIN, &v) == ESP_OK) {
        g_sched.end_min = clamp_int((int)v, 0, 1439);
    }
    if (nvs_get_i32(h, KEY_INTERVAL, &v) == ESP_OK) {
        g_sched.interval_sec = clamp_int((int)v, 1, 86400);
    }

    nvs_close(h);
    ESP_LOGI(TAG, "Loaded config: vol=%d start=%d end=%d interval=%d",
             g_volume_percent, g_sched.start_min, g_sched.end_min, g_sched.interval_sec);
}

static void nvs_save_config(void)
{
    nvs_handle_t h;
    esp_err_t err = nvs_open(NVS_NAMESPACE, NVS_READWRITE, &h);
    if (err != ESP_OK) {
        ESP_LOGE(TAG, "NVS open (RW) failed: %s", esp_err_to_name(err));
        return;
    }

    nvs_set_i32(h, KEY_VOL, g_volume_percent);
    nvs_set_i32(h, KEY_START_MIN, g_sched.start_min);
    nvs_set_i32(h, KEY_END_MIN, g_sched.end_min);
    nvs_set_i32(h, KEY_INTERVAL, g_sched.interval_sec);

    err = nvs_commit(h);
    nvs_close(h);

    if (err != ESP_OK) {
        ESP_LOGE(TAG, "NVS commit failed: %s", esp_err_to_name(err));
    } else {
        ESP_LOGI(TAG, "Saved config to NVS");
    }
}

// ===================== SD mount =====================
static esp_err_t sdcard_mount(void)
{
    ESP_LOGI(TAG, "Initializing SD card (SPI mode) ...");

    const spi_host_device_t spi_host = SPI2_HOST;

    spi_bus_config_t bus_cfg = {
        .mosi_io_num = PIN_NUM_MOSI,
        .miso_io_num = PIN_NUM_MISO,
        .sclk_io_num = PIN_NUM_CLK,
        .quadwp_io_num = -1,
        .quadhd_io_num = -1,
        .max_transfer_sz = 16 * 1024,
    };

    esp_err_t ret = spi_bus_initialize(spi_host, &bus_cfg, SPI_DMA_CH_AUTO);
    if (ret != ESP_OK && ret != ESP_ERR_INVALID_STATE) {
        ESP_LOGE(TAG, "spi_bus_initialize failed: %s", esp_err_to_name(ret));
        return ret;
    }

    sdmmc_host_t host = SDSPI_HOST_DEFAULT();
    host.slot = spi_host;

    sdspi_device_config_t slot_config = SDSPI_DEVICE_CONFIG_DEFAULT();
    slot_config.gpio_cs = PIN_NUM_CS;
    slot_config.host_id = spi_host;

    esp_vfs_fat_sdmmc_mount_config_t mount_config = {
        .format_if_mount_failed = false,
        .max_files = 8,
        .allocation_unit_size = 16 * 1024
    };

    ESP_LOGI(TAG, "Mounting filesystem at %s", MOUNT_POINT);
    ret = esp_vfs_fat_sdspi_mount(MOUNT_POINT, &host, &slot_config, &mount_config, &g_card);
    if (ret != ESP_OK) {
        ESP_LOGE(TAG, "Failed to mount SD card: %s", esp_err_to_name(ret));
        spi_bus_free(spi_host);
        return ret;
    }

    g_sd_mounted = true;
    ESP_LOGI(TAG, "SD card mounted.");
    sdmmc_card_print_info(stdout, g_card);
    return ESP_OK;
}

// ===================== Wi-Fi AP =====================
static void wifi_init_softap(void)
{
    ESP_ERROR_CHECK(esp_netif_init());
    ESP_ERROR_CHECK(esp_event_loop_create_default());

    esp_netif_create_default_wifi_ap();

    wifi_init_config_t cfg = WIFI_INIT_CONFIG_DEFAULT();
    ESP_ERROR_CHECK(esp_wifi_init(&cfg));

    wifi_config_t wifi_config = {0};
    strncpy((char *)wifi_config.ap.ssid, WIFI_AP_SSID, sizeof(wifi_config.ap.ssid));
    wifi_config.ap.ssid_len = (uint8_t)strlen(WIFI_AP_SSID);

    strncpy((char *)wifi_config.ap.password, WIFI_AP_PASS, sizeof(wifi_config.ap.password));
    wifi_config.ap.max_connection = WIFI_AP_MAX_CONN;
    wifi_config.ap.channel = WIFI_AP_CHANNEL;
    wifi_config.ap.authmode = WIFI_AUTH_WPA2_PSK;

    if (strlen(WIFI_AP_PASS) == 0) {
        wifi_config.ap.authmode = WIFI_AUTH_OPEN;
    }

    ESP_ERROR_CHECK(esp_wifi_set_mode(WIFI_MODE_AP));
    ESP_ERROR_CHECK(esp_wifi_set_config(WIFI_IF_AP, &wifi_config));
    ESP_ERROR_CHECK(esp_wifi_start());

    ESP_LOGI(TAG, "Wi-Fi AP started. SSID=%s  PW=%s  max_conn=%d",
             WIFI_AP_SSID, WIFI_AP_PASS, WIFI_AP_MAX_CONN);
    ESP_LOGI(TAG, "Browse/curl to http://192.168.4.1/");
}

// ===================== I2S TX init + playback =====================
static inline int16_t apply_volume(int16_t x, int vol_percent)
{
    int32_t y = (int32_t)x * (int32_t)vol_percent / 100;
    if (y > 32767) y = 32767;
    if (y < -32768) y = -32768;
    return (int16_t)y;
}

static void i2s_init_tx_only_philips(void)
{
    i2s_chan_config_t tx_chan_cfg = I2S_CHANNEL_DEFAULT_CONFIG(I2S_NUM_AUTO, I2S_ROLE_MASTER);
    ESP_ERROR_CHECK(i2s_new_channel(&tx_chan_cfg, &g_tx_chan, NULL));

    i2s_std_config_t tx_std_cfg = {
        .clk_cfg  = I2S_STD_CLK_DEFAULT_CONFIG(AUDIO_SAMPLE_RATE_HZ),
        .slot_cfg = I2S_STD_PHILIPS_SLOT_DEFAULT_CONFIG(I2S_DATA_BIT_WIDTH_16BIT, I2S_SLOT_MODE_STEREO),
        .gpio_cfg = {
            .mclk = I2S_GPIO_UNUSED,
            .bclk = I2S_BCLK_IO,
            .ws   = I2S_WS_IO,
            .dout = I2S_DOUT_IO,
            .din  = I2S_GPIO_UNUSED,
            .invert_flags = {
                .mclk_inv = false,
                .bclk_inv = false,
                .ws_inv   = false,
            },
        },
    };

    ESP_ERROR_CHECK(i2s_channel_init_std_mode(g_tx_chan, &tx_std_cfg));
}

static esp_err_t play_pcm_file_from_sd(const char *filename)
{
    if (!g_sd_mounted) return ESP_ERR_INVALID_STATE;

    if (xSemaphoreTake(g_play_mutex, pdMS_TO_TICKS(100)) != pdTRUE) {
        return ESP_ERR_INVALID_STATE;
    }

    esp_err_t lock_ret = sd_lock(pdMS_TO_TICKS(20000));
    if (lock_ret != ESP_OK) {
        xSemaphoreGive(g_play_mutex);
        return lock_ret;
    }

    char path[160];
    make_path(path, sizeof(path), filename);

    FILE *f = fopen(path, "rb");
    if (!f) {
        ESP_LOGW(TAG, "Failed to open %s (%s)", path, strerror(errno));
        sd_unlock();
        xSemaphoreGive(g_play_mutex);
        return ESP_FAIL;
    }

    ESP_LOGI(TAG, "Playing: %s", filename);

    uint8_t mono_bytes[AUDIO_FRAMES_PER_BUF * 2];
    int16_t *stereo = (int16_t *)calloc(AUDIO_FRAMES_PER_BUF * 2, sizeof(int16_t));
    if (!stereo) {
        fclose(f);
        sd_unlock();
        xSemaphoreGive(g_play_mutex);
        return ESP_ERR_NO_MEM;
    }

    ESP_ERROR_CHECK(i2s_channel_enable(g_tx_chan));

    while (1) {
        size_t r = fread(mono_bytes, 1, sizeof(mono_bytes), f);
        if (r == 0) break;
        if (r & 1) r--;

        int frames = (int)(r / 2);
        int vol = g_volume_percent;

        for (int i = 0; i < frames; i++) {
            const uint8_t *p = &mono_bytes[i * 2];
            int16_t mono = (int16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
            mono = apply_volume(mono, vol);
            stereo[2 * i + 0] = mono;
            stereo[2 * i + 1] = mono;
        }

        size_t bytes_written = 0;
        esp_err_t err = i2s_channel_write(g_tx_chan,
                                         stereo,
                                         (size_t)frames * 2 * sizeof(int16_t),
                                         &bytes_written,
                                         portMAX_DELAY);
        if (err != ESP_OK) {
            ESP_LOGW(TAG, "i2s_channel_write failed: %s", esp_err_to_name(err));
            break;
        }
    }

    ESP_ERROR_CHECK(i2s_channel_disable(g_tx_chan));

    free(stereo);
    fclose(f);
    sd_unlock();
    xSemaphoreGive(g_play_mutex);

    ESP_LOGI(TAG, "Done: %s", filename);
    return ESP_OK;
}

// ===================== SD file enumeration =====================
static int list_pcm_files(char names[][65], int max_files)
{
    if (!g_sd_mounted) return 0;

    int count = 0;
    DIR *dir = opendir(MOUNT_POINT);
    if (!dir) return 0;

    struct dirent *ent;
    while ((ent = readdir(dir)) != NULL && count < max_files) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        if (!ends_with_ci(ent->d_name, ".pcm")) continue;
        if (!is_safe_filename(ent->d_name)) continue;
        strncpy(names[count], ent->d_name, 65);
        names[count][64] = 0;
        count++;
    }

    closedir(dir);

    for (int i = 0; i < count; i++) {
        for (int j = i + 1; j < count; j++) {
            if (strcasecmp(names[i], names[j]) > 0) {
                char tmp[65];
                strcpy(tmp, names[i]);
                strcpy(names[i], names[j]);
                strcpy(names[j], tmp);
            }
        }
    }

    return count;
}

// ===================== Scheduler task =====================
static bool is_in_window(int now_min, int start_min, int end_min)
{
    // Supports overnight windows (e.g., 22:00 -> 06:00).
    if (start_min == end_min) return true; // interpret as 24h enabled
    if (start_min < end_min) return (now_min >= start_min && now_min <= end_min);
    return (now_min >= start_min || now_min <= end_min);
}

static void scheduler_task(void *arg)
{
    (void)arg;

    char pcm_names[32][65];
    int pcm_count = 0;
    int idx = 0;
    bool was_in_window = false;

    while (1) {
        xEventGroupClearBits(g_cfg_evt, EVT_SCHED_UPDATED);

        int now_min = minutes_since_midnight_local();
        bool in_window = is_in_window(now_min, g_sched.start_min, g_sched.end_min);

        if (in_window && !was_in_window) {
            esp_err_t lock_ret = sd_lock(pdMS_TO_TICKS(5000));
            if (lock_ret == ESP_OK) {
                pcm_count = list_pcm_files(pcm_names, 32);
                sd_unlock();
            } else {
                pcm_count = 0;
            }
            idx = 0;
            ESP_LOGI(TAG, "Window entered at %d min; found %d .pcm files", now_min, pcm_count);
        }

        was_in_window = in_window;

        if (!in_window) {
            vTaskDelay(pdMS_TO_TICKS(1000));
            continue;
        }

        if (pcm_count <= 0) {
            vTaskDelay(pdMS_TO_TICKS(2000));
            continue;
        }

        const char *fname = pcm_names[idx];
        (void)play_pcm_file_from_sd(fname);

        idx++;
        if (idx >= pcm_count) idx = 0;

        (void)xEventGroupWaitBits(
            g_cfg_evt,
            EVT_SCHED_UPDATED,
            pdTRUE,
            pdFALSE,
            pdMS_TO_TICKS((uint32_t)g_sched.interval_sec * 1000U)
        );
    }
}

// ===================== HTTP handlers =====================
// GET /api/status
static esp_err_t status_get_handler(httpd_req_t *req)
{
    char st_hhmm[6], en_hhmm[6];
    minutes_to_hhmm(g_sched.start_min, st_hhmm);
    minutes_to_hhmm(g_sched.end_min, en_hhmm);

    uint32_t free_heap = esp_get_free_heap_size();
    uint32_t min_free_heap = esp_get_minimum_free_heap_size();

    char json[512];
    snprintf(json, sizeof(json),
             "{"
             "\"ok\":true,"
             "\"sd_mounted\":%s,"
             "\"epoch\":%lld,"
             "\"volume\":%d,"
             "\"free_heap\":%u,"
             "\"min_free_heap\":%u,"
             "\"schedule\":{"
               "\"start\":\"%s\","
               "\"end\":\"%s\","
               "\"interval_sec\":%d"
             "}"
             "}",
             g_sd_mounted ? "true" : "false",
             (long long)epoch_now(),
             g_volume_percent,
             (unsigned)free_heap,
             (unsigned)min_free_heap,
             st_hhmm, en_hhmm, g_sched.interval_sec);
    return send_json(req, 200, json);
}

// GET /api/ls (lists SD root)

// GET /api/info?name=CLIP01.PCM   -> { ok:true, name:"...", size:123, crc32:"a1b2c3d4" }
static esp_err_t info_get_handler(httpd_req_t *req)
{
    if (!g_sd_mounted) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_not_mounted\"}");

    char name[80];
    if (!get_query_param(req, "name", name, sizeof(name))) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_name\"}");
    }
    if (!is_safe_filename(name)) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_name\"}");
    }

    char path[192];
    make_path(path, sizeof(path), name);

    esp_err_t lock_ret = sd_lock(pdMS_TO_TICKS(20000));
    if (lock_ret != ESP_OK) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_busy\"}");

    struct stat st;
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode)) {
        sd_unlock();
        return send_json(req, 404, "{\"ok\":false,\"err\":\"not_found\"}");
    }

    FILE *f = fopen(path, "rb");
    if (!f) {
        sd_unlock();
        return send_json(req, 500, "{\"ok\":false,\"err\":\"fopen_failed\"}");
    }

    uint32_t crc = 0;
    static uint8_t buf[4096];
    size_t n;
    while ((n = fread(buf, 1, sizeof(buf), f)) > 0) {
        crc = esp_rom_crc32_le(crc, buf, n);
    }
    fclose(f);
    sd_unlock();

    char json[256];
    snprintf(json, sizeof(json),
             "{"
             "\"ok\":true,"
             "\"name\":\"%s\","
             "\"size\":%lld,"
             "\"crc32\":\"%08x\""
             "}",
             name,
             (long long)st.st_size,
             (unsigned)crc);
    return send_json(req, 200, json);
}

static esp_err_t ls_get_handler(httpd_req_t *req)
{
    if (!g_sd_mounted) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_not_mounted\"}");

    esp_err_t lock_ret = sd_lock(pdMS_TO_TICKS(2000));
    if (lock_ret != ESP_OK) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_busy\"}");

    DIR *dir = opendir(MOUNT_POINT);
    if (!dir) {
        sd_unlock();
        return send_json(req, 500, "{\"ok\":false,\"err\":\"opendir_failed\"}");
    }

    httpd_resp_set_type(req, "application/json");
    httpd_resp_set_hdr(req, "Connection", "close");
    httpd_resp_sendstr_chunk(req, "{\"ok\":true,\"dir\":\"/\",\"files\":[");

    bool first = true;
    struct dirent *ent;
    while ((ent = readdir(dir)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;

        char fullpath[320];
        int n = snprintf(fullpath, sizeof(fullpath), "%s/%s", MOUNT_POINT, ent->d_name);
        if (n < 0 || n >= (int)sizeof(fullpath)) continue;

        struct stat st;
        long long size = -1;
        if (stat(fullpath, &st) == 0) size = (long long)st.st_size;

        char esc[96];
        json_escape_and_print(esc, sizeof(esc), ent->d_name);

        char item[220];
        snprintf(item, sizeof(item),
                 "%s{\"name\":\"%s\",\"size\":%lld}",
                 first ? "" : ",",
                 esc, size);
        httpd_resp_sendstr_chunk(req, item);
        first = false;
    }

    closedir(dir);
    sd_unlock();

    httpd_resp_sendstr_chunk(req, "]}");
    httpd_resp_sendstr_chunk(req, NULL);
    return ESP_OK;
}

// POST /api/rm?name=FILE
static esp_err_t rm_post_handler(httpd_req_t *req)
{
    if (!g_sd_mounted) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_not_mounted\"}");

    char name[80];
    if (!get_query_param(req, "name", name, sizeof(name))) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_name\"}");
    }
    if (!is_safe_filename(name)) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_name\"}");
    }

    char path[160];
    make_path(path, sizeof(path), name);

    esp_err_t lock_ret = sd_lock(pdMS_TO_TICKS(5000));
    if (lock_ret != ESP_OK) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_busy\"}");

    int rc = unlink(path);
    sd_unlock();

    if (rc != 0) return send_json(req, 404, "{\"ok\":false,\"err\":\"not_found_or_unlink_failed\"}");
    return send_json(req, 200, "{\"ok\":true}");
}

// POST /api/upload?name=FILE   (raw body is file contents)
static esp_err_t upload_post_handler(httpd_req_t *req)
{
    if (!g_sd_mounted) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_not_mounted\"}");

    char name[80];
    if (!get_query_param(req, "name", name, sizeof(name))) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_name\"}");
    }
    if (!is_safe_filename(name)) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_name\"}");
    }
    if (req->content_len <= 0) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"empty_body\"}");
    }

    char final_path[192];
    char part_path[192];
    make_path(final_path, sizeof(final_path), name);
    make_part_path(part_path, sizeof(part_path), name);

    esp_err_t lock_ret = sd_lock(pdMS_TO_TICKS(20000));
    if (lock_ret != ESP_OK) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_busy\"}");

    FILE *f = NULL;
    int total = 0;
    uint32_t crc = 0;

    // Remove any prior partial file
    unlink(part_path);

    f = fopen(part_path, "wb");
    if (!f) {
        sd_unlock();
        ESP_LOGE(TAG, "Upload fopen failed: %s (%s)", part_path, strerror(errno));
        return send_json(req, 500, "{\"ok\":false,\"err\":\"fopen_failed\"}");
    }

    ESP_LOGI(TAG, "Upload start: %s (%d bytes)", name, (int)req->content_len);

    static char buf[4096]; // static reduces stack pressure in httpd task
    int remaining = req->content_len;

    while (remaining > 0) {
        int to_read = (remaining > (int)sizeof(buf)) ? (int)sizeof(buf) : remaining;
        int r = httpd_req_recv(req, buf, to_read);

        if (r == HTTPD_SOCK_ERR_TIMEOUT) {
            // Not fatal; keep waiting for the next chunk.
            continue;
        }
        if (r <= 0) {
            int err = errno;
            fclose(f);
            f = NULL;
            unlink(part_path);
            sd_unlock();
            ESP_LOGE(TAG, "Upload recv failed r=%d errno=%d", r, err);
            return send_json(req, 500, "{\"ok\":false,\"err\":\"recv_failed\"}");
        }

        crc = esp_rom_crc32_le(crc, (const uint8_t *)buf, (size_t)r);


        size_t w = fwrite(buf, 1, r, f);
        if (w != (size_t)r) {
            int err = errno;
            fclose(f);
            f = NULL;
            unlink(part_path);
            sd_unlock();
            ESP_LOGE(TAG, "Upload fwrite failed errno=%d", err);
            return send_json(req, 500, "{\"ok\":false,\"err\":\"write_failed\"}");
        }

        remaining -= r;
        total += r;
    }

    // IMPORTANT: close before rename (FATFS reliability)
    fflush(f);
    fclose(f);
    f = NULL;

    // Replace existing file if present
    unlink(final_path);

    if (rename(part_path, final_path) != 0) {
        int err = errno;
        unlink(part_path);
        sd_unlock();
        ESP_LOGE(TAG, "rename(%s -> %s) failed errno=%d", part_path, final_path, err);
        return send_json(req, 500, "{\"ok\":false,\"err\":\"rename_failed\"}");
    }

    sd_unlock();

    // If we added/updated a .pcm, wake scheduler quickly
    if (ends_with_ci(name, ".pcm")) {
        xEventGroupSetBits(g_cfg_evt, EVT_SCHED_UPDATED);
    }

    ESP_LOGI(TAG, "Upload complete: %s (%d bytes)", name, total);

    char json[128];
    snprintf(json, sizeof(json), "{\"ok\":true,\"bytes\":%d,\"crc32\":\"%08x\"}", total, (unsigned)crc);
    return send_json(req, 200, json);
}

// POST /api/time?epoch=1700000000
static esp_err_t time_post_handler(httpd_req_t *req)
{
    char epoch_s[24];
    if (!get_query_param(req, "epoch", epoch_s, sizeof(epoch_s))) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_epoch\"}");
    }

    long long epoch = atoll(epoch_s);
    if (epoch < 1700000000LL || epoch > 4102444800LL) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"epoch_out_of_range\"}");
    }

    struct timeval tv = { .tv_sec = (time_t)epoch, .tv_usec = 0 };
    settimeofday(&tv, NULL);

    char json[128];
    snprintf(json, sizeof(json), "{\"ok\":true,\"epoch\":%lld}", epoch);
    return send_json(req, 200, json);
}

// GET /api/time
static esp_err_t time_get_handler(httpd_req_t *req)
{
    time_t now = time(NULL);
    struct tm t;
    localtime_r(&now, &t);
    char buf[64];
    strftime(buf, sizeof(buf), "%Y-%m-%d %H:%M:%S", &t);

    char json[192];
    snprintf(json, sizeof(json),
             "{\"ok\":true,\"epoch\":%lld,\"local\":\"%s\"}",
             (long long)now, buf);
    return send_json(req, 200, json);
}

// POST /api/schedule?start=08:00&end=20:00&interval=60
static esp_err_t schedule_post_handler(httpd_req_t *req)
{
    char start_s[16], end_s[16], interval_s[16];
    bool have_any = false;

    int st = g_sched.start_min;
    int en = g_sched.end_min;
    int iv = g_sched.interval_sec;

    if (get_query_param(req, "start", start_s, sizeof(start_s))) {
        if (!parse_hhmm(start_s, &st)) return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_start\"}");
        have_any = true;
    }
    if (get_query_param(req, "end", end_s, sizeof(end_s))) {
        if (!parse_hhmm(end_s, &en)) return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_end\"}");
        have_any = true;
    }
    if (get_query_param(req, "interval", interval_s, sizeof(interval_s))) {
        iv = atoi(interval_s);
        if (iv < 1 || iv > 86400) return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_interval\"}");
        have_any = true;
    }

    if (!have_any) return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_params\"}");

    g_sched.start_min = st;
    g_sched.end_min = en;
    g_sched.interval_sec = iv;

    nvs_save_config();
    xEventGroupSetBits(g_cfg_evt, EVT_SCHED_UPDATED);

    char st_hhmm[6], en_hhmm[6];
    minutes_to_hhmm(g_sched.start_min, st_hhmm);
    minutes_to_hhmm(g_sched.end_min, en_hhmm);

    char json[256];
    snprintf(json, sizeof(json),
             "{\"ok\":true,\"start\":\"%s\",\"end\":\"%s\",\"interval_sec\":%d}",
             st_hhmm, en_hhmm, g_sched.interval_sec);
    return send_json(req, 200, json);
}

// GET /api/schedule
static esp_err_t schedule_get_handler(httpd_req_t *req)
{
    char st_hhmm[6], en_hhmm[6];
    minutes_to_hhmm(g_sched.start_min, st_hhmm);
    minutes_to_hhmm(g_sched.end_min, en_hhmm);

    char json[192];
    snprintf(json, sizeof(json),
             "{\"ok\":true,\"start\":\"%s\",\"end\":\"%s\",\"interval_sec\":%d}",
             st_hhmm, en_hhmm, g_sched.interval_sec);
    return send_json(req, 200, json);
}

// POST /api/volume?value=60
static esp_err_t volume_post_handler(httpd_req_t *req)
{
    char v_s[16];
    if (!get_query_param(req, "value", v_s, sizeof(v_s))) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_value\"}");
    }
    int v = atoi(v_s);
    if (v < VOL_MIN || v > VOL_MAX) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"value_out_of_range\"}");
    }
    g_volume_percent = v;
    nvs_save_config();

    char json[64];
    snprintf(json, sizeof(json), "{\"ok\":true,\"volume\":%d}", g_volume_percent);
    return send_json(req, 200, json);
}

// POST /api/play?name=FILE.PCM
static esp_err_t play_post_handler(httpd_req_t *req)
{
    if (!g_sd_mounted) return send_json(req, 500, "{\"ok\":false,\"err\":\"sd_not_mounted\"}");

    char name[80];
    if (!get_query_param(req, "name", name, sizeof(name))) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"missing_name\"}");
    }
    if (!is_safe_filename(name) || !ends_with_ci(name, ".pcm")) {
        return send_json(req, 400, "{\"ok\":false,\"err\":\"bad_name\"}");
    }

    esp_err_t err = play_pcm_file_from_sd(name);
    if (err != ESP_OK) return send_json(req, 500, "{\"ok\":false,\"err\":\"play_failed\"}");
    return send_json(req, 200, "{\"ok\":true}");
}

// ===================== HTTP server =====================
static httpd_handle_t start_webserver(void)
{
    httpd_config_t config = HTTPD_DEFAULT_CONFIG();
    config.server_port = 80;
    config.lru_purge_enable = true;

    // Keep what you had, plus critical stability setting:
    config.max_uri_handlers = 16;
    config.recv_wait_timeout = 15;  // seconds
    config.send_wait_timeout = 15;  // seconds

    // BIG stability improvement for uploads/handlers:
    config.stack_size = 12288;

    httpd_handle_t server = NULL;
    esp_err_t ret = httpd_start(&server, &config);
    if (ret != ESP_OK) {
        ESP_LOGE(TAG, "httpd_start failed: %s", esp_err_to_name(ret));
        return NULL;
    }

    httpd_uri_t uri_status  = { .uri="/api/status",   .method=HTTP_GET,  .handler=status_get_handler,    .user_ctx=NULL };
    httpd_uri_t uri_ls      = { .uri="/api/ls",       .method=HTTP_GET,  .handler=ls_get_handler,        .user_ctx=NULL };
    httpd_uri_t uri_info    = { .uri="/api/info",     .method=HTTP_GET,  .handler=info_get_handler,      .user_ctx=NULL };
    httpd_uri_t uri_upload  = { .uri="/api/upload",   .method=HTTP_POST, .handler=upload_post_handler,   .user_ctx=NULL };
    httpd_uri_t uri_rm      = { .uri="/api/rm",       .method=HTTP_POST, .handler=rm_post_handler,       .user_ctx=NULL };

    httpd_uri_t uri_time_g  = { .uri="/api/time",     .method=HTTP_GET,  .handler=time_get_handler,      .user_ctx=NULL };
    httpd_uri_t uri_time_p  = { .uri="/api/time",     .method=HTTP_POST, .handler=time_post_handler,     .user_ctx=NULL };

    httpd_uri_t uri_sched_g = { .uri="/api/schedule", .method=HTTP_GET,  .handler=schedule_get_handler,  .user_ctx=NULL };
    httpd_uri_t uri_sched_p = { .uri="/api/schedule", .method=HTTP_POST, .handler=schedule_post_handler, .user_ctx=NULL };

    httpd_uri_t uri_vol_p   = { .uri="/api/volume",   .method=HTTP_POST, .handler=volume_post_handler,   .user_ctx=NULL };
    httpd_uri_t uri_play_p  = { .uri="/api/play",     .method=HTTP_POST, .handler=play_post_handler,     .user_ctx=NULL };

    httpd_register_uri_handler(server, &uri_status);
    httpd_register_uri_handler(server, &uri_ls);
    httpd_register_uri_handler(server, &uri_info);
    httpd_register_uri_handler(server, &uri_upload);
    httpd_register_uri_handler(server, &uri_rm);

    httpd_register_uri_handler(server, &uri_time_g);
    httpd_register_uri_handler(server, &uri_time_p);

    httpd_register_uri_handler(server, &uri_sched_g);
    httpd_register_uri_handler(server, &uri_sched_p);

    httpd_register_uri_handler(server, &uri_vol_p);
    httpd_register_uri_handler(server, &uri_play_p);

    ESP_LOGI(TAG, "HTTP server started.");
    ESP_LOGI(TAG, "Examples:");
    ESP_LOGI(TAG, "  curl http://192.168.4.1/api/status");
    ESP_LOGI(TAG, "  curl http://192.168.4.1/api/ls");
    ESP_LOGI(TAG, "  curl -X POST \"http://192.168.4.1/api/upload?name=CLIP01.PCM\" --data-binary \"@CLIP01.PCM\"");
    ESP_LOGI(TAG, "  curl -X POST \"http://192.168.4.1/api/time?epoch=1735689600\"");
    ESP_LOGI(TAG, "  curl -X POST \"http://192.168.4.1/api/schedule?start=08:00&end=20:00&interval=60\"");
    ESP_LOGI(TAG, "  curl -X POST \"http://192.168.4.1/api/volume?value=60\"");
    ESP_LOGI(TAG, "  curl -X POST \"http://192.168.4.1/api/play?name=CLIP01.PCM\"");
    return server;
}

// ===================== app_main =====================
void app_main(void)
{
    ESP_LOGI(TAG, "Booting...");

    g_sd_mutex = xSemaphoreCreateMutex();
    g_play_mutex = xSemaphoreCreateMutex();
    g_cfg_evt = xEventGroupCreate();

    esp_err_t ret = nvs_flash_init();
    if (ret == ESP_ERR_NVS_NO_FREE_PAGES || ret == ESP_ERR_NVS_NEW_VERSION_FOUND) {
        ESP_ERROR_CHECK(nvs_flash_erase());
        ESP_ERROR_CHECK(nvs_flash_init());
    }

    nvs_load_config();

    // Init I2S
    i2s_init_tx_only_philips();

    // Mount SD
    ret = sdcard_mount();
    if (ret != ESP_OK) {
        ESP_LOGE(TAG, "SD mount failed; continuing without SD.");
        g_sd_mounted = false;
    }

    // Start AP + HTTP
    wifi_init_softap();
    start_webserver();

    // Scheduler task
    xTaskCreate(scheduler_task, "scheduler_task", 6144, NULL, 5, NULL);

    while (1) {
        vTaskDelay(pdMS_TO_TICKS(1000));
    }
}
