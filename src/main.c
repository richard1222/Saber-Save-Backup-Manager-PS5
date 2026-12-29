/* Saber Save Backup Manager — PS5 app tile PPSA99361 (ps5link title).
   Web UI on port 8732. Lists /user/home/<id>/savedata per user/title,
   backs up to /mnt/usb0/SaberSaveBackups/<stamp>/ if USB present else
   /data/SaberSaveBackups/<stamp>/ (pull that folder to Neptune over FTP).
   Restore needs POST + per-launch confirm token + confirm=RESTORE, takes a
   pre-restore backup of live saves first, never deletes live save files.
   Keeps newest 5 own backups (and 5 pre-restore folders) per root.
   Single-threaded iterative HTTP: no fork(), no pthread. opendir() is
   broken in ps5link titles; directory scan uses open()+getdents().
   Main-thread stack is tiny on FW 14.42, so every buffer is static and
   directory walks are iterative with explicit stacks. Only hand-declared
   ps5link catalog imports. A sandboxed title may not see /user, /data or
   /mnt — the UI reports that honestly instead of faking success. */
#include <stddef.h>
#include <stdint.h>
#include <stdarg.h>

extern void *malloc(size_t);
extern void *realloc(void *, size_t);
extern void free(void *);
extern void *memcpy(void *, const void *, size_t);
extern void *memset(void *, int, size_t);
extern size_t strlen(const char *);
extern int strcmp(const char *, const char *);
extern int strncmp(const char *, const char *, size_t);
extern char *strchr(const char *, int);
extern char *strrchr(const char *, int);
extern int snprintf(char *, size_t, const char *, ...);
extern int vsnprintf(char *, size_t, const char *, va_list);
extern int sscanf(const char *, const char *, ...);
extern int open(const char *, int, ...);
extern int close(int);
extern long read(int, void *, size_t);
extern long write(int, const void *, size_t);
extern long lseek(int, long, int);
extern int getdents(int, char *, int);
extern int mkdir(const char *, unsigned int);
extern int rmdir(const char *);
extern int unlink(const char *);
extern long time(long *);
extern int getpid(void);
extern int socket(int, int, int);
extern int bind(int, const void *, unsigned int);
extern int listen(int, int);
extern int accept(int, void *, unsigned int *);
extern long send(int, const void *, size_t, int);
extern long recv(int, void *, size_t, int);
extern int shutdown(int, int);
extern int setsockopt(int, int, int, const void *, unsigned int);
extern int sceKernelSendNotificationRequest(int, void *, size_t, int);

#define PORT 8732
#define PMAX 640
#define KEEP 5
#define O_RDONLY 0
#define O_WRONLY 1
#define O_CREAT 0x0200
#define O_TRUNC 0x0400
#define O_APPEND 0x0008
#define O_DIRECTORY 0x00020000
#define SEEK_END 2
#define DT_DIR 4

static char g_token[17];
static char g_last[256] = "never";
static char g_log[40][256];
static int g_log_n;

static void notify(const char *fmt, ...) {
  static char req[3120];
  va_list ap;
  memset(req, 0, sizeof req);
  va_start(ap, fmt);
  vsnprintf(req + 45, 3075, fmt, ap);
  va_end(ap);
  sceKernelSendNotificationRequest(0, req, sizeof req, 0);
}

/* ---- timestamp stamp YYYYMMDD-HHMMSS (UTC, manual civil conversion) ---- */
static void make_stamp(char *out, size_t n, long t) {
  long days = t / 86400, secs = t % 86400;
  if (secs < 0) { secs += 86400; days--; }
  long z = days + 719468;
  long era = (z >= 0 ? z : z - 146096) / 146097;
  unsigned doe = (unsigned)(z - era * 146097);
  unsigned yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
  long y = (long)yoe + era * 400;
  unsigned doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
  unsigned mp = (5 * doy + 2) / 153;
  unsigned d = doy - (153 * mp + 2) / 5 + 1;
  unsigned m = mp + (mp < 10 ? 3 : -9);
  y += (m <= 2);
  snprintf(out, n, "%04ld%02u%02u-%02ld%02ld%02ld", y, m, d,
           secs / 3600, (secs / 60) % 60, secs % 60);
}
static int is_digit(char c) { return c >= '0' && c <= '9'; }
static int is_stamp(const char *s) {
  if (strlen(s) != 15 || s[8] != '-') return 0;
  for (int i = 0; i < 15; i++)
    if (i != 8 && !is_digit(s[i])) return 0;
  return 1;
}
static int is_pre(const char *s) {
  return strncmp(s, "pre-restore-", 12) == 0 && is_stamp(s + 12);
}
static int safe_name(const char *s) {
  if (!s[0] || !strcmp(s, ".") || !strcmp(s, "..")) return 0;
  for (const char *p = s; *p; p++) {
    char c = *p;
    if (!(is_digit(c) || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
          c == '_' || c == '-' || c == '.'))
      return 0;
  }
  return 1;
}

/* ---- growable string (heap) ---- */
typedef struct { char *buf; size_t len, cap; } sb_t;
static void sb_put(sb_t *s, const char *data, size_t n) {
  if (s->len + n + 1 > s->cap) {
    size_t cap = s->cap ? s->cap : 4096;
    while (s->len + n + 1 > cap) cap *= 2;
    s->buf = realloc(s->buf, cap);
    s->cap = cap;
  }
  memcpy(s->buf + s->len, data, n);
  s->len += n;
  s->buf[s->len] = 0;
}
static void sb_str(sb_t *s, const char *z) { sb_put(s, z, strlen(z)); }
static void sb_fmt(sb_t *s, const char *fmt, ...) {
  static char tmp[1024];
  va_list ap; va_start(ap, fmt);
  vsnprintf(tmp, sizeof tmp, fmt, ap);
  va_end(ap);
  sb_str(s, tmp);
}
static void sb_json_str(sb_t *s, const char *z) {
  sb_str(s, "\"");
  for (const unsigned char *p = (const unsigned char *)z; *p; p++) {
    if (*p == '"' || *p == '\\') { char b[2] = {'\\', (char)*p}; sb_put(s, b, 2); }
    else if (*p < 0x20) sb_fmt(s, "\\u%04x", *p);
    else sb_put(s, (const char *)p, 1);
  }
  sb_str(s, "\"");
}

/* ---- filesystem helpers (iterative, static buffers) ---- */
static int dir_exists(const char *path) {
  int fd = open(path, O_RDONLY | O_DIRECTORY);
  if (fd < 0) return 0;
  close(fd);
  return 1;
}
static void mkdirs(const char *path) {
  static char buf[PMAX];
  snprintf(buf, sizeof buf, "%s", path);
  for (char *p = buf + 1; *p; p++) {
    if (*p == '/') { *p = 0; mkdir(buf, 0777); *p = '/'; }
  }
  mkdir(buf, 0777);
}

typedef struct { char names[256][128]; unsigned char types[256]; int n; } ents_t;
static ents_t ents_a, ents_b, ents_c;
static int list_dir(const char *path, ents_t *e) {
  static char buf[32768];
  e->n = 0;
  int fd = open(path, O_RDONLY | O_DIRECTORY);
  if (fd < 0) return -1;
  int n;
  while ((n = getdents(fd, buf, (int)sizeof buf)) > 0) {
    int off = 0;
    while (off + 8 <= n) {
      unsigned char *d = (unsigned char *)buf + off;
      unsigned int reclen = d[4] | (d[5] << 8);
      unsigned int type = d[6];
      unsigned int namlen = d[7];
      if (reclen < 8 || off + (int)reclen > n) break;
      off += (int)reclen;
      if (namlen > 127) namlen = 127;
      if (e->n >= 256) continue;
      memcpy(e->names[e->n], d + 8, namlen);
      e->names[e->n][namlen] = 0;
      e->types[e->n] = (unsigned char)type;
      if (!strcmp(e->names[e->n], ".") || !strcmp(e->names[e->n], "..") ||
          e->names[e->n][0] == 0)
        continue;
      e->n++;
    }
  }
  close(fd);
  return e->n;
}
static int entry_is_dir(const char *parent, const char *name, unsigned char type) {
  if (type == DT_DIR) return 1;
  if (type != 0) return 0;
  static char p[PMAX];
  snprintf(p, sizeof p, "%s/%s", parent, name);
  return dir_exists(p);
}

#define STACK_MAX 1024
static char stack_a[STACK_MAX][PMAX];
static char stack_b[STACK_MAX][PMAX];

static void dir_stats(const char *root, long *files, long long *bytes) {
  *files = 0; *bytes = 0;
  int sp = 0, guard = 0;
  snprintf(stack_a[sp++], PMAX, "%s", root);
  while (sp > 0 && guard++ < 200000) {
    static char cur[PMAX];
    snprintf(cur, sizeof cur, "%s", stack_a[--sp]);
    if (list_dir(cur, &ents_c) < 0) continue;
    for (int i = 0; i < ents_c.n; i++) {
      static char p[PMAX];
      if (snprintf(p, sizeof p, "%s/%s", cur, ents_c.names[i]) >= PMAX) continue;
      if (entry_is_dir(cur, ents_c.names[i], ents_c.types[i])) {
        if (sp < STACK_MAX) snprintf(stack_a[sp++], PMAX, "%s", p);
      } else {
        int f = open(p, O_RDONLY);
        if (f >= 0) {
          long sz = lseek(f, 0, SEEK_END);
          if (sz > 0) *bytes += sz;
          close(f);
        }
        (*files)++;
      }
    }
  }
}

static int copy_file(const char *src, const char *dst, long long *bytes) {
  static char buf[65536];
  int in = open(src, O_RDONLY);
  if (in < 0) return -1;
  int out = open(dst, O_WRONLY | O_CREAT | O_TRUNC, 0666);
  if (out < 0) { close(in); return -1; }
  long r;
  int rc = 0;
  while ((r = read(in, buf, sizeof buf)) > 0) {
    long off = 0;
    while (off < r) {
      long w = write(out, buf + off, (size_t)(r - off));
      if (w <= 0) { rc = -1; break; }
      off += w;
    }
    if (rc) break;
    *bytes += r;
  }
  if (r < 0) rc = -1;
  close(in);
  close(out);
  return rc;
}

/* Copy tree src->dst merging into dst; never deletes anything in dst. */
static int copy_tree(const char *src, const char *dst, long *files,
                     long long *bytes) {
  int sp = 0, rc = 0, guard = 0;
  mkdirs(dst);
  snprintf(stack_a[sp], PMAX, "%s", src);
  snprintf(stack_b[sp], PMAX, "%s", dst);
  sp++;
  while (sp > 0 && guard++ < 200000) {
    sp--;
    static char cur_s[PMAX], cur_d[PMAX];
    snprintf(cur_s, sizeof cur_s, "%s", stack_a[sp]);
    snprintf(cur_d, sizeof cur_d, "%s", stack_b[sp]);
    if (list_dir(cur_s, &ents_c) < 0) { rc = -1; continue; }
    for (int i = 0; i < ents_c.n; i++) {
      static char ps[PMAX], pd[PMAX];
      if (snprintf(ps, sizeof ps, "%s/%s", cur_s, ents_c.names[i]) >= PMAX ||
          snprintf(pd, sizeof pd, "%s/%s", cur_d, ents_c.names[i]) >= PMAX) {
        rc = -1; continue;
      }
      if (entry_is_dir(cur_s, ents_c.names[i], ents_c.types[i])) {
        mkdirs(pd);
        if (sp < STACK_MAX) {
          snprintf(stack_a[sp], PMAX, "%s", ps);
          snprintf(stack_b[sp], PMAX, "%s", pd);
          sp++;
        } else rc = -1;
      } else {
        if (copy_file(ps, pd, bytes) != 0) rc = -1;
        else (*files)++;
      }
    }
  }
  return rc;
}

/* Delete tree — only ever called on our own backup folders (prune/empty). */
static void delete_tree(const char *root) {
  static char dirs[STACK_MAX][PMAX];
  int sp = 0, nd = 0, guard = 0;
  snprintf(stack_a[sp++], PMAX, "%s", root);
  while (sp > 0 && guard++ < 200000) {
    static char cur[PMAX];
    snprintf(cur, sizeof cur, "%s", stack_a[--sp]);
    if (nd < STACK_MAX) snprintf(dirs[nd++], PMAX, "%s", cur);
    if (list_dir(cur, &ents_c) < 0) continue;
    for (int i = 0; i < ents_c.n; i++) {
      static char p[PMAX];
      if (snprintf(p, sizeof p, "%s/%s", cur, ents_c.names[i]) >= PMAX) continue;
      if (entry_is_dir(cur, ents_c.names[i], ents_c.types[i])) {
        if (sp < STACK_MAX) snprintf(stack_a[sp++], PMAX, "%s", p);
      } else unlink(p);
    }
  }
  for (int i = nd - 1; i >= 0; i--) rmdir(dirs[i]);
}

static const char *usb_root(void) { return "/mnt/usb0/SaberSaveBackups"; }
static const char *data_root(void) { return "/data/SaberSaveBackups"; }
static int usb_present(void) { return dir_exists("/mnt/usb0"); }
static const char *dest_root(void) {
  return usb_present() ? usb_root() : data_root();
}

static void log_action(const char *fmt, ...) {
  static char line[256];
  static char stamp[32];
  va_list ap; va_start(ap, fmt);
  vsnprintf(line, sizeof line, fmt, ap);
  va_end(ap);
  make_stamp(stamp, sizeof stamp, time(NULL));
  if (g_log_n < 40) {
    snprintf(g_log[g_log_n++], 256, "%s %s", stamp, line);
  } else {
    for (int i = 1; i < 40; i++) memcpy(g_log[i - 1], g_log[i], 256);
    snprintf(g_log[39], 256, "%s %s", stamp, line);
  }
  /* best-effort append to log file in current dest root */
  static char p[PMAX];
  mkdirs(dest_root());
  snprintf(p, sizeof p, "%s/saber-save-manager.log", dest_root());
  int fd = open(p, O_WRONLY | O_CREAT | O_APPEND, 0666);
  if (fd >= 0) {
    static char out[320];
    int n = snprintf(out, sizeof out, "%s %s\n", stamp, line);
    write(fd, out, (size_t)n);
    close(fd);
  }
}

/* Prune own stamp backups and pre-restore folders in root to newest KEEP. */
static void prune_root(const char *root) {
  for (int kind = 0; kind < 2; kind++) {
    static char names[128][64];
    int n = 0;
    if (list_dir(root, &ents_a) < 0) return;
    for (int i = 0; i < ents_a.n && n < 128; i++) {
      const char *nm = ents_a.names[i];
      if ((kind == 0 && is_stamp(nm)) || (kind == 1 && is_pre(nm)))
        snprintf(names[n++], 64, "%s", nm);
    }
    /* insertion sort, newest (lexically largest) first */
    for (int i = 1; i < n; i++) {
      static char key[64];
      snprintf(key, sizeof key, "%s", names[i]);
      int j = i - 1;
      while (j >= 0 && strcmp(names[j], key) < 0) {
        memcpy(names[j + 1], names[j], 64);
        j--;
      }
      memcpy(names[j + 1], key, 64);
    }
    for (int i = KEEP; i < n; i++) {
      static char p[PMAX];
      snprintf(p, sizeof p, "%s/%s", root, names[i]);
      delete_tree(p);
      log_action("pruned old %s %s", kind ? "pre-restore" : "backup", p);
    }
  }
}

/* Copy every /user/home/<id>/savedata into <dst>/<id>/savedata. */
static int backup_live_to(const char *dst, long *files, long long *bytes,
                          int *users) {
  *files = 0; *bytes = 0; *users = 0;
  if (list_dir("/user/home", &ents_a) < 0) return -1;
  static char user_names[256][128];
  int nu = ents_a.n;
  for (int i = 0; i < nu; i++) snprintf(user_names[i], 128, "%s", ents_a.names[i]);
  int rc = 0;
  for (int i = 0; i < nu; i++) {
    if (!safe_name(user_names[i])) continue;
    static char src[PMAX], out[PMAX];
    snprintf(src, sizeof src, "/user/home/%s/savedata", user_names[i]);
    if (!dir_exists(src)) continue;
    snprintf(out, sizeof out, "%s/%s/savedata", dst, user_names[i]);
    if (copy_tree(src, out, files, bytes) != 0) rc = -1;
    (*users)++;
  }
  return (*users > 0) ? rc : -2;
}

static int do_backup(char *msg, size_t mlen) {
  static char stamp[32], dst[PMAX];
  long t = time(NULL);
  const char *root = dest_root();
  for (int tries = 0; tries < 60; tries++) {
    make_stamp(stamp, sizeof stamp, t + tries);
    snprintf(dst, sizeof dst, "%s/%s", root, stamp);
    if (!dir_exists(dst)) break;
  }
  mkdirs(dst);
  if (!dir_exists(dst)) {
    snprintf(msg, mlen, "cannot create %s (sandbox may block this path)", dst);
    log_action("backup FAILED: %s", msg);
    return -1;
  }
  long files; long long bytes; int users;
  int rc = backup_live_to(dst, &files, &bytes, &users);
  if (rc == -2) {
    delete_tree(dst);
    snprintf(msg, mlen,
             "no save data found under /user/home (sandbox may block it)");
    log_action("backup FAILED: %s", msg);
    return -1;
  }
  prune_root(root);
  snprintf(g_last, sizeof g_last, "%s -> %s (%ld files, %lld bytes)%s",
           stamp, dst, files, bytes, rc ? " WITH ERRORS" : "");
  snprintf(msg, mlen, "%s", g_last);
  log_action("backup %s", g_last);
  return rc;
}

static int do_restore(const char *root_label, const char *name, char *msg,
                      size_t mlen) {
  if (!is_stamp(name) && !is_pre(name)) {
    snprintf(msg, mlen, "bad backup name");
    return -1;
  }
  const char *root = !strcmp(root_label, "usb") ? usb_root() : data_root();
  static char src[PMAX];
  snprintf(src, sizeof src, "%s/%s", root, name);
  if (!dir_exists(src)) {
    snprintf(msg, mlen, "backup not found: %s", src);
    return -1;
  }
  /* 1. pre-restore backup of live saves — abort restore if it fails */
  static char stamp[32], pre[PMAX];
  long t = time(NULL);
  for (int tries = 0; tries < 60; tries++) {
    make_stamp(stamp, sizeof stamp, t + tries);
    snprintf(pre, sizeof pre, "%s/pre-restore-%s", dest_root(), stamp);
    if (!dir_exists(pre)) break;
  }
  mkdirs(pre);
  long files; long long bytes; int users;
  int rc = backup_live_to(pre, &files, &bytes, &users);
  if (rc != 0) {
    snprintf(msg, mlen,
             "pre-restore backup failed (rc %d, %s) - restore aborted, "
             "live saves untouched", rc, pre);
    log_action("restore ABORTED: %s", msg);
    return -1;
  }
  log_action("pre-restore backup %s (%ld files, %lld bytes)", pre, files, bytes);
  /* 2. copy backup users over live, merging; never delete live files */
  if (list_dir(src, &ents_a) < 0) {
    snprintf(msg, mlen, "cannot read backup %s", src);
    return -1;
  }
  static char user_names[256][128];
  int nu = ents_a.n;
  for (int i = 0; i < nu; i++) snprintf(user_names[i], 128, "%s", ents_a.names[i]);
  long rfiles = 0; long long rbytes = 0; int rusers = 0, rrc = 0;
  for (int i = 0; i < nu; i++) {
    if (!safe_name(user_names[i])) continue;
    static char s[PMAX], d[PMAX];
    snprintf(s, sizeof s, "%s/%s/savedata", src, user_names[i]);
    if (!dir_exists(s)) continue;
    snprintf(d, sizeof d, "/user/home/%s/savedata", user_names[i]);
    if (copy_tree(s, d, &rfiles, &rbytes) != 0) rrc = -1;
    rusers++;
  }
  if (rusers == 0) {
    snprintf(msg, mlen, "backup %s has no user savedata - nothing restored", src);
    log_action("restore FAILED: %s", msg);
    return -1;
  }
  prune_root(dest_root());
  snprintf(msg, mlen,
           "restored %s (%ld files, %lld bytes, %d users)%s; "
           "previous live saves kept in %s",
           src, rfiles, rbytes, rusers, rrc ? " WITH ERRORS" : "", pre);
  snprintf(g_last, sizeof g_last, "restore %s", name);
  log_action("restore %s", msg);
  return rrc;
}

/* ---- HTTP ---- */
static int send_all(int fd, const void *buf, size_t n) {
  const char *p = buf;
  while (n) {
    long w = send(fd, p, n, 0);
    if (w <= 0) return -1;
    p += w; n -= (size_t)w;
  }
  return 0;
}
static void send_resp(int fd, int code, const char *ctype, const char *body,
                      size_t len) {
  static char hdr[512];
  int n = snprintf(hdr, sizeof hdr,
    "HTTP/1.1 %d %s\r\nContent-Type: %s\r\nContent-Length: %zu\r\n"
    "Cache-Control: no-store\r\nConnection: close\r\n\r\n",
    code, code == 200 ? "OK" : code == 403 ? "Forbidden" : "Error",
    ctype, len);
  send_all(fd, hdr, (size_t)n);
  if (len) send_all(fd, body, len);
}
static void send_json_msg(int fd, int ok, const char *msg) {
  sb_t s = {0};
  sb_fmt(&s, "{\"ok\":%s,\"msg\":", ok ? "true" : "false");
  sb_json_str(&s, msg);
  sb_str(&s, "}");
  send_resp(fd, ok ? 200 : 403, "application/json", s.buf ? s.buf : "{}", s.len);
  free(s.buf);
}

static const char *PAGE =
"<!doctype html><html><head><meta charset=utf-8>"
"<meta name=viewport content='width=device-width,initial-scale=1'>"
"<title>Saber Save Backup Manager</title><style>"
"body{background:#0b0e1a;color:#e8ecff;font-family:system-ui,sans-serif;margin:0;padding:20px}"
"h1{color:#7dd3fc}h2{color:#a5b4fc;margin-top:28px}"
"button{background:#2563eb;color:#fff;border:0;border-radius:8px;padding:10px 18px;font-size:16px;cursor:pointer}"
"button.danger{background:#b91c1c}.row{padding:6px 0;border-bottom:1px solid #1e293b}"
".dim{color:#94a3b8}.warn{color:#fbbf24}pre{background:#111827;padding:10px;border-radius:8px;overflow:auto;font-size:12px}"
"</style></head><body><h1>Saber Save Backup Manager</h1>"
"<div id=s>loading...</div>"
"<p><button onclick=bak()>Backup Now</button></p>"
"<p class=dim>Backups go to USB <b>/mnt/usb0/SaberSaveBackups</b> if a USB drive is present, "
"otherwise <b>/data/SaberSaveBackups</b> on the PS5 — pull that folder to Neptune over FTP (port 2121) "
"to keep a PC copy. Newest 5 backups are kept. Timestamps are UTC.</p>"
"<h2>Save data on this PS5</h2><div id=saves></div>"
"<h2>Backups</h2><div id=backups></div>"
"<p class=warn>Restore overwrites live save files with the backup copy (files only in the live "
"save are kept, never deleted). Close the game first. A pre-restore backup of your current saves "
"is taken automatically before any restore.</p>"
"<h2>Log</h2><pre id=log></pre>"
"<script>"
"let TOKEN='';"
"function fmt(b){return b>1048576?(b/1048576).toFixed(1)+' MB':(b/1024).toFixed(1)+' KB'}"
"async function load(){let r=await fetch('/api/status');let d=await r.json();TOKEN=d.token;"
"document.getElementById('s').innerHTML='Last: '+d.last+'<br>Destination: <b>'+d.dest+'</b>'+"
"(d.usb?' (USB)':' (internal — pull /data/SaberSaveBackups to Neptune via FTP)')+"
"(d.user_home?'':'<br><span class=warn>/user/home not visible to this app (sandbox) — backup/restore will fail until that changes.</span>');"
"let h='';for(let x of d.saves)h+='<div class=row>'+x.user+' / '+x.title+' <span class=dim>'+fmt(x.bytes)+', '+x.files+' files</span></div>';"
"document.getElementById('saves').innerHTML=h||'No save folders visible.';"
"h='';for(let b of d.backups)h+='<div class=row>'+b.name+' <span class=dim>['+b.root+'] '+fmt(b.bytes)+', '+b.files+' files</span> '"
"+'<button class=danger onclick=\"restore(\\''+b.root+'\\',\\''+b.name+'\\')\">Restore</button></div>';"
"document.getElementById('backups').innerHTML=h||'No backups yet.';"
"document.getElementById('log').textContent=d.log.join('\\n')}"
"async function bak(){if(!confirm('Back up all save data now?'))return;"
"document.getElementById('s').textContent='backing up...';"
"let r=await fetch('/api/backup',{method:'POST',body:'token='+TOKEN});let d=await r.json();alert(d.msg);load()}"
"async function restore(root,name){let t=prompt('Restore '+name+' over your live saves?\\nA pre-restore backup is taken first.\\nType RESTORE to confirm:');"
"if(t!=='RESTORE'){alert('Cancelled.');return}"
"let r=await fetch('/api/restore',{method:'POST',body:'token='+TOKEN+'&confirm=RESTORE&root='+root+'&name='+encodeURIComponent(name)});"
"let d=await r.json();alert(d.msg);load()}"
"load()</script></body></html>";

static void status_json(int fd) {
  sb_t s = {0};
  sb_str(&s, "{\"ok\":true,\"token\":");
  sb_json_str(&s, g_token);
  sb_str(&s, ",\"last\":"); sb_json_str(&s, g_last);
  sb_str(&s, ",\"dest\":"); sb_json_str(&s, dest_root());
  sb_fmt(&s, ",\"usb\":%s,\"user_home\":%s,\"saves\":[",
         usb_present() ? "true" : "false",
         dir_exists("/user/home") ? "true" : "false");
  int first = 1, shown = 0;
  if (list_dir("/user/home", &ents_a) >= 0) {
    static char users[256][128];
    int nu = ents_a.n;
    for (int i = 0; i < nu; i++) snprintf(users[i], 128, "%s", ents_a.names[i]);
    for (int u = 0; u < nu && shown < 512; u++) {
      if (!safe_name(users[u])) continue;
      static char sd[PMAX];
      snprintf(sd, sizeof sd, "/user/home/%s/savedata", users[u]);
      if (list_dir(sd, &ents_b) < 0) continue;
      static char titles[256][128];
      unsigned char ttypes[256];
      int nt = ents_b.n;
      for (int i = 0; i < nt; i++) {
        snprintf(titles[i], 128, "%s", ents_b.names[i]);
        ttypes[i] = ents_b.types[i];
      }
      for (int i = 0; i < nt && shown < 512; i++) {
        static char p[PMAX];
        snprintf(p, sizeof p, "%s/%s", sd, titles[i]);
        long files; long long bytes;
        if (entry_is_dir(sd, titles[i], ttypes[i])) {
          dir_stats(p, &files, &bytes);
        } else {
          files = 1; bytes = 0;
          int f = open(p, O_RDONLY);
          if (f >= 0) { long sz = lseek(f, 0, SEEK_END); if (sz > 0) bytes = sz; close(f); }
        }
        if (!first) sb_str(&s, ",");
        first = 0; shown++;
        sb_str(&s, "{\"user\":"); sb_json_str(&s, users[u]);
        sb_str(&s, ",\"title\":"); sb_json_str(&s, titles[i]);
        sb_fmt(&s, ",\"files\":%ld,\"bytes\":%lld}", files, bytes);
      }
    }
  }
  sb_str(&s, "],\"backups\":[");
  first = 1;
  const char *roots[2] = { usb_root(), data_root() };
  const char *labels[2] = { "usb", "data" };
  for (int r = 0; r < 2; r++) {
    if (list_dir(roots[r], &ents_a) < 0) continue;
    static char names[256][128];
    int nn = ents_a.n;
    for (int i = 0; i < nn; i++) snprintf(names[i], 128, "%s", ents_a.names[i]);
    /* newest first */
    for (int i = 1; i < nn; i++) {
      static char key[128];
      snprintf(key, sizeof key, "%s", names[i]);
      int j = i - 1;
      while (j >= 0 && strcmp(names[j], key) < 0) {
        memcpy(names[j + 1], names[j], 128);
        j--;
      }
      memcpy(names[j + 1], key, 128);
    }
    for (int i = 0; i < nn; i++) {
      if (!is_stamp(names[i]) && !is_pre(names[i])) continue;
      static char p[PMAX];
      snprintf(p, sizeof p, "%s/%s", roots[r], names[i]);
      long files; long long bytes;
      dir_stats(p, &files, &bytes);
      if (!first) sb_str(&s, ",");
      first = 0;
      sb_str(&s, "{\"name\":"); sb_json_str(&s, names[i]);
      sb_str(&s, ",\"root\":"); sb_json_str(&s, labels[r]);
      sb_fmt(&s, ",\"files\":%ld,\"bytes\":%lld}", files, bytes);
    }
  }
  sb_str(&s, "],\"log\":[");
  for (int i = 0; i < g_log_n; i++) {
    if (i) sb_str(&s, ",");
    sb_json_str(&s, g_log[i]);
  }
  sb_str(&s, "]}");
  send_resp(fd, 200, "application/json", s.buf ? s.buf : "{}", s.len);
  free(s.buf);
}

static int hexval(char c) {
  if (is_digit(c)) return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}
static int get_field(const char *body, const char *key, char *out, size_t n) {
  size_t kl = strlen(key);
  out[0] = 0;
  for (const char *p = body; *p; p++) {
    if ((p == body || p[-1] == '&') && strncmp(p, key, kl) == 0 && p[kl] == '=') {
      const char *v = p + kl + 1;
      size_t o = 0;
      while (*v && *v != '&' && o + 1 < n) {
        if (*v == '%' && hexval(v[1]) >= 0 && hexval(v[2]) >= 0) {
          out[o++] = (char)(hexval(v[1]) * 16 + hexval(v[2]));
          v += 3;
        } else if (*v == '+') { out[o++] = ' '; v++; }
        else out[o++] = *v++;
      }
      out[o] = 0;
      return 1;
    }
  }
  return 0;
}

static const char *find_ci(const char *hay, const char *needle) {
  size_t nl = strlen(needle);
  for (; *hay; hay++) {
    size_t i = 0;
    while (i < nl && hay[i]) {
      char a = hay[i], b = needle[i];
      if (a >= 'A' && a <= 'Z') a += 32;
      if (b >= 'A' && b <= 'Z') b += 32;
      if (a != b) break;
      i++;
    }
    if (i == nl) return hay;
  }
  return NULL;
}

static void handle_conn(int fd) {
  static char req[16384];
  size_t used = 0;
  const char *hdr_end = NULL;
  long content_len = 0;
  while (used < sizeof req - 1) {
    long r = recv(fd, req + used, sizeof req - 1 - used, 0);
    if (r <= 0) break;
    used += (size_t)r;
    req[used] = 0;
    if (!hdr_end) {
      hdr_end = find_ci(req, "\r\n\r\n");
      if (hdr_end) {
        const char *cl = find_ci(req, "\r\nContent-Length:");
        if (cl && cl < hdr_end) sscanf(cl + 17, " %ld", &content_len);
      }
    }
    if (hdr_end && (long)(used - (size_t)(hdr_end + 4 - req)) >= content_len)
      break;
  }
  req[used] = 0;
  static char method[16], target[1024];
  method[0] = target[0] = 0;
  sscanf(req, "%15s %1023s", method, target);
  char *q = strchr(target, '?');
  if (q) *q = 0;
  const char *body = hdr_end ? hdr_end + 4 : "";
  static char msg[512], f_token[64], f_confirm[64], f_root[64], f_name[128];

  if (!strcmp(method, "GET") &&
      (!strcmp(target, "/") || !strcmp(target, "/index.html"))) {
    send_resp(fd, 200, "text/html; charset=utf-8", PAGE, strlen(PAGE));
  } else if (!strcmp(method, "GET") && !strcmp(target, "/api/status")) {
    status_json(fd);
  } else if (!strcmp(method, "POST") && !strcmp(target, "/api/backup")) {
    get_field(body, "token", f_token, sizeof f_token);
    if (strcmp(f_token, g_token) != 0) {
      send_json_msg(fd, 0, "bad confirm token - reload the page");
    } else {
      int rc = do_backup(msg, sizeof msg);
      send_json_msg(fd, rc == 0, msg);
    }
  } else if (!strcmp(method, "POST") && !strcmp(target, "/api/restore")) {
    get_field(body, "token", f_token, sizeof f_token);
    get_field(body, "confirm", f_confirm, sizeof f_confirm);
    get_field(body, "root", f_root, sizeof f_root);
    get_field(body, "name", f_name, sizeof f_name);
    if (strcmp(f_token, g_token) != 0) {
      send_json_msg(fd, 0, "bad confirm token - reload the page");
    } else if (strcmp(f_confirm, "RESTORE") != 0) {
      send_json_msg(fd, 0, "restore not confirmed (confirm=RESTORE required)");
    } else {
      int rc = do_restore(f_root, f_name, msg, sizeof msg);
      send_json_msg(fd, rc == 0, msg);
    }
  } else {
    const char *b = "not found\n";
    send_resp(fd, 404, "text/plain", b, strlen(b));
  }
  shutdown(fd, 2);
  close(fd);
}

int main(void) {
  unsigned long x = (unsigned long)time(NULL) * 2654435761ul ^
                    (unsigned long)getpid() * 40503ul ^ 0x9e3779b9ul;
  for (int i = 0; i < 16; i++) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    g_token[i] = "0123456789abcdef"[x & 15];
  }
  g_token[16] = 0;
  int s = socket(2 /* AF_INET */, 1 /* SOCK_STREAM */, 0);
  if (s < 0) { notify("Saber Save Backup: socket failed"); return 1; }
  int one = 1;
  setsockopt(s, 0xffff /* SOL_SOCKET */, 4 /* SO_REUSEADDR */, &one, sizeof one);
  struct {
    unsigned char len, family;
    unsigned short port;
    unsigned int addr;
    char zero[8];
  } addr;
  memset(&addr, 0, sizeof addr);
  addr.len = 16;
  addr.family = 2;
  addr.port = (unsigned short)((PORT << 8) | (PORT >> 8));
  if (bind(s, &addr, 16) != 0) {
    notify("Saber Save Backup: port %d busy (already running?)", PORT);
    close(s);
    return 1;
  }
  if (listen(s, 16) != 0) {
    notify("Saber Save Backup: listen failed");
    close(s);
    return 1;
  }
  notify("Saber Save Backup Manager running: http://192.168.1.103:%d", PORT);
  for (;;) {
    int fd = accept(s, NULL, NULL);
    if (fd < 0) continue;
    handle_conn(fd);
  }
  return 0;
}
