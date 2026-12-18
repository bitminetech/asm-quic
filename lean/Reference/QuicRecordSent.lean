import Reference.QuicHeapAlloc
import Reference.QuicRecordAt
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.RecordSent

open Quic.HeapAlloc (Bytes readLE Write)

/-- The request is the 144-byte post-seal view in include/state.inc.
    The caller establishes both extents independently of the stored words. -/
structure Input where
  extent : Nat
  arena : Bytes
  request : Bytes

namespace Input

def conn (x : Input) := readLE x.request 0 8
def pn (x : Input) := readLE x.request 8 8
def space (x : Input) := readLE x.request 16 8
def flags (x : Input) := readLE x.request 24 8
def count (x : Input) := readLE x.request 32 8
def size (x : Input) := readLE x.request 40 8
def now (x : Input) := readLE x.arena 208 8
def ring (x : Input) := readLE x.arena (x.conn + 2192) 8
def capacity (x : Input) := readLE x.arena (x.conn + 2200) 8
def head (x : Input) := readLE x.arena (x.conn + 2208) 8
def used (x : Input) := readLE x.arena (x.conn + 2216) 8
def flight (x : Input) := readLE x.arena (x.conn + 2224) 8
def record (x : Input) := x.ring + ((x.head + x.used) % x.capacity) * 128
def selected (x : Input) : Space.PacketNumberSpace :=
  if x.space = 0 then .initial else if x.space = 1 then .handshake else .applicationData
def base (x : Input) := x.conn + Space.offset x.selected
def outstanding (x : Input) := readLE x.arena (x.base + 488) 8
def inFlight (x : Input) := x.flags.testBit 2
def eliciting (x : Input) := x.flags.testBit 1
def refBytes (x : Input) := x.count * 16

/-- SR_INFO has a 16-bit size followed by space, flags and count bytes.
    SRF_LIVE occupies bit zero of the flag byte and is clear on input. -/
def info (x : Input) := x.size + 2^16 * x.space + 2^24 * (x.flags + 1) + 2^32 * x.count

def reserve (x : Input) :=
  (Write.mk (x.conn + 2216) 8 (x.used + 1)).apply x.arena
def numbered (x : Input) := (Write.mk x.record 8 x.pn).apply x.reserve
def stamped (x : Input) := (Write.mk (x.record + 8) 8 x.now).apply x.numbered
def header (x : Input) := (Write.mk (x.record + 16) 8 x.info).apply x.stamped

def copied (x : Input) : Bytes := fun i =>
  if x.record + 24 ≤ i ∧ i < x.record + 24 + x.refBytes then
    x.request (48 + (i - (x.record + 24)))
  else x.header i

def accounted (x : Input) : Bytes :=
  if x.inFlight then (Write.mk (x.conn + 2224) 8 (x.flight + x.size)).apply x.copied
  else x.copied

def incremented (x : Input) :=
  (Write.mk (x.base + 488) 8 (x.outstanding + 1)).apply x.accounted
def sent (x : Input) := (Write.mk (x.base + 64) 8 x.now).apply x.incremented

def timer (x : Input) : SetLossTimer.RFC9002.Inputs :=
  SetLossTimer.RFC9002.inputsAt (fun off => BitVec.ofNat 64 (readLE x.sent off.toNat 8))
    (BitVec.ofNat 64 x.conn) 208

/-- RFC 9002 Appendix A.5, using the repository's reserved ring and
    scheduling policy. Only eliciting packets update the per-space clock
    and re-evaluate the loss timer against the newly recorded packet. -/
def after (x : Input) : Bytes :=
  if x.eliciting then
    (Write.mk (x.conn + 2304) 8 (SetLossTimer.RFC9002.choose x.timer).toNat).apply x.sent
  else x.accounted

end Input

def reference (x : Input) : Nat × Bytes := (0, x.after)

end Quic.RecordSent
