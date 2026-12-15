import Models.QuicDropSpaceRecordsARM64
import Expected.QuicDropSpaceRecordsBaseline
import Expected.QuicRingTidyARM64Trace
import Expected.QuicRecordAtARM64Baseline
import Expected.QuicSetLossTimerARM64

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def fp (b : Buffers) := b.sp - 112

def setup (b : Buffers) : List Event :=
  [.fetch (addr b.base 0),.write (fp b) 16,.fetch (addr b.base 1),
   .fetch (addr b.base 2),.write (fp b+16) 16,.fetch (addr b.base 3),.write (fp b+32) 16,
   .fetch (addr b.base 4),.write (fp b+48) 16,.fetch (addr b.base 5),.write (fp b+64) 16,
   .fetch (addr b.base 6),.write (fp b+80) 16,.fetch (addr b.base 7),
   .fetch (addr b.base 8),.read (b.request+0) 8,.fetch (addr b.base 9),
   .fetch (addr b.base 10),.read (b.request+8) 8,.fetch (addr b.base 11)]

def test (b : Buffers) (q : Request) : List Event :=
  [.fetch (addr b.base 12),.read (conn b q+2216) 8,.fetch (addr b.base 13),.fetch (addr b.base 14)]

def lookup (b : Buffers) (q : Request) : List Event :=
  [.fetch (addr b.base 15),.fetch (addr b.base 16),.write (fp b+96) 8,
   .fetch (addr b.base 17),.fetch (addr b.base 18),.fetch (addr b.base 19),.fetch (addr b.base 20)] ++
  (Quic.RecordAt.ARM64.expectedTrace (b.base-720) (conn b q) (fp b+96) (fp b+104)).map Event.nested

def probe (b : Buffers) (r : Ring) (i : Nat) : List Event :=
  [.fetch (addr b.base 21),.read (fp b+104) 8,.fetch (addr b.base 22),.fetch (addr b.base 23),
   .fetch (addr b.base 24),.read (offset b.state (r.infoOffset i)) 8,
   .fetch (addr b.base 25),.fetch (addr b.base 26)]

def selectSpace (b : Buffers) : List Event :=
  [.fetch (addr b.base 27),.fetch (addr b.base 28),.fetch (addr b.base 29)]

def clear (b : Buffers) (r : Ring) (i : Nat) : List Event :=
  [.fetch (addr b.base 30),.fetch (addr b.base 31),.write (offset b.state (r.infoOffset i)) 8,
   .fetch (addr b.base 32),.fetch (addr b.base 33),.fetch (addr b.base 34)]

def subtract (b : Buffers) (q : Request) : List Event :=
  [.fetch (addr b.base 35),.fetch (addr b.base 36),.read (conn b q+2224) 8,
   .fetch (addr b.base 37),.fetch (addr b.base 38),.fetch (addr b.base 39),
   .write (conn b q+2224) 8,.fetch (addr b.base 40)]

def choose (b : Buffers) (q : Request) (r : Ring) (i : Nat) (row : PublicRecord) :=
  if row.live then selectSpace b ++
    (if row.space = q.space then clear b r i ++ (if row.flight then subtract b q else []) else [])
  else []

def visit (k : Public) (i : Nat) :=
  test k.b k.q ++ (lookup k.b k.q ++ (probe k.b k.r i ++ choose k.b k.q k.r i (k.record i)))

def spaceEvents (b : Buffers) : List Event :=
  let x := b.base - 2816
  [.fetch (addr b.base 41),.fetch (addr b.base 42),.write (fp b+96) 8,
   .fetch (addr b.base 43),.fetch (addr b.base 44),.fetch (addr b.base 45)] ++
  [(x,some (fp b+96,8),none),(x+4,none,none),(x+8,none,none),(x+12,none,none),
   (x+16,none,some (fp b+104,8)),(x+20,none,none),(x+24,none,none)].map Event.nested

def zeroEvents (b : Buffers) (q : Request) : List Event :=
  [.fetch (addr b.base 46),.read (fp b+104) 8,.fetch (addr b.base 47),
   .fetch (addr b.base 48),.write (offset b.state (spaceOutstanding q)) 8,
   .fetch (addr b.base 49),.read (conn b q+2216) 8,.fetch (addr b.base 50)]

def slotAddress (b : Buffers) (r : Ring) (j : Nat) :=
  offset b.state r.records + (BitVec.ofNat 64 j <<< (7 : Nat)) + 16

def tidyTrace (k : Public) : List Quic.RingTidy.ARM64.TraceEvent :=
  let x := k.b.base-80
  let m := conn k.b k.q+2200
  [(x,some (m,8),none),(x+4,some (m+8,8),none),(x+8,some (m+16,8),none)] ++
    (Quic.RingTidy.ARM64.scanTrace x (slotAddress k.b k.r) (active k)
      k.r.capacity k.r.head k.r.count ++
     [(addr x 14,none,some (m+8,8)),(addr x 15,none,some (m+16,8)),
      (addr x 16,none,none),(addr x 17,none,none)])

def tidyEvents (k : Public) : List Event :=
  [.fetch (addr k.b.base 51),.fetch (addr k.b.base 52),.read (conn k.b k.q+2192) 8,
   .fetch (addr k.b.base 53),.fetch (addr k.b.base 54)] ++ (tidyTrace k).map Event.nested

def restore (b : Buffers) : List Event :=
  [.fetch (addr b.base 55),.fetch (addr b.base 56),.read (fp b+80) 16,
   .fetch (addr b.base 57),.read (fp b+64) 16,.fetch (addr b.base 58),.read (fp b+48) 16,
   .fetch (addr b.base 59),.read (fp b+32) 16,.fetch (addr b.base 60),.read (fp b+16) 16,
   .fetch (addr b.base 61),.read (fp b) 16,.fetch (addr b.base 62)]

def finish (k : Public) :=
  test k.b k.q ++ (spaceEvents k.b ++ (zeroEvents k.b k.q ++
    ((if k.r.count = 0 then [] else tidyEvents k) ++ restore k.b)))

def schedule : Schedule Event := ⟨fun k => setup k.b,visit,finish⟩

end Quic.DropSpaceRecords.ARM64
