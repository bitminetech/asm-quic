typedef unsigned long long word;
extern word quic_stream_credit(const word *config, word *connection, word *stream);

enum {
    CONFIG = 192 / 8 + 2, CONNECTION = 2520 / 8 + 2, STREAM = 352 / 8 + 2,
    CONNECTION_WINDOW = 104 / 8 + 1, STREAM_WINDOW = 112 / 8 + 1,
    CONNECTION_FLAGS = 72 / 8 + 1, CONNECTION_DONE = 2144 / 8 + 1, CONNECTION_MAX = 2128 / 8 + 1,
    STREAM_FLAGS = 48 / 8 + 1, STREAM_DONE = 312 / 8 + 1, STREAM_FINAL = 328 / 8 + 1, STREAM_MAX = 336 / 8 + 1
};

#define NO_FINAL (~0ULL)
#define CAP ((1ULL << 62) - 1)

struct credit {
    word window, done, limit, flags;
};

struct vector {
    struct credit stream, connection;
    word final, stream_limit, stream_flags, connection_limit, connection_flags;
};

/* Expected from RFC 9000 §§4.1–4.2, §16 and the local half-window policy. */
static const struct vector vectors[] = {
    {{8, 4, 8, 1}, {10, 5, 10, 2}, NO_FINAL, 12, 4097, 15, 130},
    {{8, 3, 8, 1}, {10, 4, 10, 2}, NO_FINAL, 8, 1, 10, 2},
    {{5, 3, 5, 1}, {5, 2, 5, 2}, NO_FINAL, 8, 4097, 5, 2},
    {{5, 2, 5, 1}, {5, 3, 5, 2}, NO_FINAL, 5, 1, 8, 130},
    {{1, 1, 1, 1}, {1, 0, 1, 2}, NO_FINAL, 2, 4097, 1, 2},
    {{1, 0, 1, 1}, {1, 1, 1, 2}, NO_FINAL, 1, 1, 2, 130},
    {{0, 0, 0, 1}, {0, 0, 0, 2}, NO_FINAL, 0, 1, 0, 2},
    {{8, 4, 8, 257}, {10, 5, 10, 2}, NO_FINAL, 8, 257, 15, 130},
    {{8, 4, 8, 1}, {10, 5, 10, 2}, 4, 8, 1, 15, 130},
    {{8, CAP - 4, CAP - 3, 1}, {10, CAP - 5, CAP - 1, 2}, NO_FINAL, CAP, 4097, CAP, 130},
    {{8, CAP - 4, CAP, 1}, {10, CAP - 5, CAP, 2}, NO_FINAL, CAP, 1, CAP, 2},
    {{8, 4, 8, 4097}, {10, 5, 10, 130}, NO_FINAL, 12, 4097, 15, 130},
};

static void init(word *buffer, unsigned size, word seed) {
    for (unsigned i = 0; i < size; ++i)
        buffer[i] = ((word)i + seed) * 0xdeadbeef2345abc1ULL + 0x92a81badULL;
}

static int match(const word *actual, const word *expected, unsigned size) {
    for (unsigned i = 0; i < size; ++i)
        if (actual[i] != expected[i])
            return 0;
    return 1;
}

static int check(const struct vector *v) {
    word config[CONFIG], conn[CONNECTION], stream[STREAM];
    word expected_config[CONFIG], expected_conn[CONNECTION], expected_stream[STREAM];
    init(config, CONFIG, 0);
    init(conn, CONNECTION, 100);
    init(stream, STREAM, 500);
    config[CONNECTION_WINDOW] = v->connection.window;
    config[STREAM_WINDOW] = v->stream.window;
    conn[CONNECTION_DONE] = v->connection.done;
    conn[CONNECTION_MAX] = v->connection.limit;
    conn[CONNECTION_FLAGS] = v->connection.flags;
    stream[STREAM_DONE] = v->stream.done;
    stream[STREAM_MAX] = v->stream.limit;
    stream[STREAM_FLAGS] = v->stream.flags;
    stream[STREAM_FINAL] = v->final;
    for (unsigned i = 0; i < CONFIG; ++i) expected_config[i] = config[i];
    for (unsigned i = 0; i < CONNECTION; ++i) expected_conn[i] = conn[i];
    for (unsigned i = 0; i < STREAM; ++i) expected_stream[i] = stream[i];
    expected_conn[CONNECTION_MAX] = v->connection_limit;
    expected_conn[CONNECTION_FLAGS] = v->connection_flags;
    expected_stream[STREAM_MAX] = v->stream_limit;
    expected_stream[STREAM_FLAGS] = v->stream_flags;
    if (quic_stream_credit(config + 1, conn + 1, stream + 1) != 0) return 1;
    if (!match(config, expected_config, CONFIG)) return 2;
    if (!match(conn, expected_conn, CONNECTION)) return 3;
    if (!match(stream, expected_stream, STREAM)) return 4;
    return 0;
}

int run(void) {
    for (unsigned i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        int status = check(&vectors[i]);
        if (status) return 4 * i + status;
    }
    return 0;
}

int main(void) { return run(); }
