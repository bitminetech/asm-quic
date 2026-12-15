import Proofs.QuicHistoryReserveSpill
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Publish

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {data : Bytes} {j : Nat}

def spill (c : Call os) (s : Cpu) (j : Nat) (x : Address) :=
  {s with mem := s.mem.writeSize .q (slot c.d.b os.profile j) x}

theorem spillSafe (c : Call os) (f : ScratchSlot os.profile j) :
    inside (frame c.d.b) (slot c.d.b os.profile j) 8 := by
  rw [← frameIs os];exact f.within c.d

theorem spillView (c : Call os) (s : Cpu) (f : ScratchSlot os.profile j) (x : Address) :
    bytes (spill c s j x).mem = Registered.put (bytes s.mem) (slot c.d.b os.profile j) x.toNat :=
  putView s.mem _ _ (f.top c.d)

theorem spillRead (c : Call os) (s : Cpu) (f : ScratchSlot os.profile j) (x : Address) :
    readLE (bytes (spill c s j x).mem) (slot c.d.b os.profile j).toNat 8 = x.toNat := by
  rw [spillView c s f]
  exact putRead x.isLt

theorem Ready.spilled (h : Ready c data s) (f : ScratchSlot os.profile j) (x : Address) :
    Ready c data (spill c s j x) := by
  have view : View c data 6 (spill c s j x) := by
    unfold View
    rw [spillView c s f]
    apply h.view.spill f.fit
    exact fun i hi => f.apart i (Nat.lt_of_lt_of_le hi h.view.bound)
  exact ⟨view,view.images,view.outside,h.live,h.sp,h.ambient⟩

theorem freeLink (c : Call os) :
    Offset c.d.b.entry 439 + (-76327) = c.d.b.release ∧
      HeapFree.Registered.returnPC c.d.freeLoad = Offset c.d.b.entry 444 :=
  freePosition (d := c.d) c.data.loaded (by cases os <;> decide +kernel)
    (by cases os <;> decide +kernel) (by cases os <;> decide)

theorem allocLink (c : Call os) :
    Offset c.d.b.entry 272 + (-76400) = c.d.b.allocator ∧
      HeapAlloc.Registered.returnPC c.d.allocLoad = Offset c.d.b.entry 277 :=
  allocPosition (d := c.d) c.data.loaded (by cases os <;> decide +kernel)
    (by cases os <;> decide +kernel) (by cases os <;> decide)


end Quic.HistoryReserve.X86_64
