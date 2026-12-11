#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* The assembly test shim passes the portable state, request, and ranges. */
typedef uint64_t Word;
extern Word offsets[];
extern int test_on_ack(Word *state, Word *connection, Word space,
                       const Word *ranges, Word count, Word delay);

enum Offset {
  NOW, ROLE, STATE, FLAGS, SPACES, SPACE_SIZE, LARGEST, LOSS_TIME, ELICITING,
  LAST_ELICITING, SENT, CAPACITY, HEAD, COUNT, FLIGHT, CWND, SSTHRESH,
  RECOVERY, RTT_FIRST, RTT_LATEST, PTO, TIMER
};
enum { APP = 2, HANDSHAKE = 1, ACKED = 4, NONELICITING = 8 };
enum { CONN_START = 4096, RING_START = 8192, HISTORY_START = 12288,
       RING_CAPACITY = 8, RECORD_SIZE = 128 };
static Word buffer[16384 / sizeof(Word)];
static Word *const connection = buffer + CONN_START / sizeof(Word);
static Word *const ring = buffer + RING_START / sizeof(Word);
static Word *const history = buffer + HISTORY_START / sizeof(Word);
static Word *const trailer =
    buffer + (RING_START + RING_CAPACITY * RECORD_SIZE) / sizeof(Word);

#define FIELD(base, field) ((base)[offsets[(field)] / sizeof(Word)])
#define SPACE(i, field) \
  (connection[(offsets[SPACES] + (i) * offsets[SPACE_SIZE] + offsets[(field)]) / sizeof(Word)])

static void reset(void) {
  memset(buffer, 0, sizeof(buffer));
  FIELD(buffer, NOW) = 2000;
  FIELD(connection, STATE) = 2;
  FIELD(connection, ROLE) = 1;
  FIELD(connection, CWND) = 12000;
  FIELD(connection, SSTHRESH) = UINT64_MAX;
  FIELD(connection, RTT_FIRST) = UINT64_MAX;
  FIELD(connection, PTO) = 5;
  FIELD(connection, TIMER) = 12345;
  FIELD(connection, SENT) = RING_START;
  FIELD(connection, CAPACITY) = RING_CAPACITY;
  trailer[0] = HISTORY_START;
  trailer[1] = RING_CAPACITY;
  for (unsigned space = 0; space < 3; ++space) {
    SPACE(space, LARGEST) = UINT64_MAX;
    SPACE(space, LOSS_TIME) = UINT64_MAX;
    SPACE(space, LAST_ELICITING) = UINT64_MAX;
  }
}

static Word *add_history(Word pn, Word time, Word info) {
  Word *row = history + 3 * trailer[2]++;
  row[0] = pn;
  row[1] = time;
  row[2] = info;
  return row;
}

static void add_eliciting(Word pn, Word time) {
  Word *record = ring + 16 * FIELD(connection, COUNT)++;
  record[0] = pn;
  record[1] = time;
  record[2] = 1200 | ((Word)APP << 16) | ((Word)7 << 24);
  add_history(pn, time, APP);
  SPACE(APP, ELICITING)++;
  SPACE(APP, LAST_ELICITING) = time;
  FIELD(connection, FLIGHT) += 1200;
}

static void ack_pair(void) {
  assert(test_on_ack(buffer, connection, APP, (Word[]){4, 4, 2, 2}, 2, 0) == 0);
  assert(FIELD(connection, FLIGHT) == 0);
  assert(FIELD(connection, COUNT) == 0);
}

static void first_sample(Word eliciting_time, Word ack_only_time) {
  reset();
  add_eliciting(2, eliciting_time);
  Word *largest = add_history(4, ack_only_time, APP | NONELICITING);
  ack_pair();
  assert(largest[2] == (APP | NONELICITING | ACKED));
  assert(FIELD(connection, RTT_FIRST) == 2000);
  assert(FIELD(connection, RTT_LATEST) == 2000 - ack_only_time);
}

int main(void) {
  first_sample(1600, 1750);
  first_sample(1750, 1750); /* Send-time tie with the oldest live eliciting. */

  reset();
  add_eliciting(2, 1600);
  Word *largest = add_history(4, 1750, APP | NONELICITING);
  assert(test_on_ack(buffer, connection, APP, (Word[]){4, 4}, 1, 0) == 0);
  assert(largest[2] == (APP | NONELICITING | ACKED));
  assert(SPACE(APP, LARGEST) == 4);
  assert(FIELD(connection, RTT_FIRST) == UINT64_MAX);
  assert(FIELD(connection, PTO) == 0 && FIELD(connection, TIMER) != 12345);
  assert(FIELD(connection, COUNT) == 1 && FIELD(connection, FLIGHT) == 1200);
  FIELD(connection, PTO) = 5;
  assert(test_on_ack(buffer, connection, APP, (Word[]){4, 4}, 1, 0) == 0);
  assert(FIELD(connection, PTO) == 5);
  ack_pair(); /* The prior ACK-only ACK cannot supply this first sample. */
  assert(FIELD(connection, RTT_FIRST) == UINT64_MAX);

  reset();
  add_eliciting(2, 1600);
  largest = add_history(4, 1750, HANDSHAKE | NONELICITING);
  ack_pair();
  assert(largest[2] == (HANDSHAKE | NONELICITING));
  assert(FIELD(connection, RTT_FIRST) == UINT64_MAX);

  reset();
  add_eliciting(2, 1600);
  largest = add_history(4, 1750, APP); /* Retired eliciting, no live record. */
  ack_pair();
  assert(largest[2] == (APP | ACKED));
  assert(FIELD(connection, RTT_FIRST) == UINT64_MAX);

  reset();
  add_eliciting(2, 1600);
  Word *smaller = add_history(3, 1700, APP | NONELICITING);
  largest = add_history(4, 1750, APP); /* No positive non-eliciting provenance. */
  assert(test_on_ack(buffer, connection, APP, (Word[]){2, 4}, 1, 0) == 0);
  assert(smaller[2] == (APP | NONELICITING | ACKED));
  assert(largest[2] == (APP | ACKED));
  assert(FIELD(connection, RTT_FIRST) == UINT64_MAX);

  puts("quic_on_ack RTT provenance vectors passed");
}
