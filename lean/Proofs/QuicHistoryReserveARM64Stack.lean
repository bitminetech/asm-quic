import Proofs.QuicHistoryReserveSpill
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Publish

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

variable {data : Bytes} {j : Nat}

def spill (c : Call os) (s : State) (j : Nat) (x : Address) :=
  {s with mem := s.mem.write64 (slot c.d.b os.profile j) x}

theorem spillSafe (c : Call os) (f : ScratchSlot os.profile j) :
    inside (frame c.d.b) (slot c.d.b os.profile j) 8 := by
  rw [← frameIs os];exact f.within c.d

theorem spillView (c : Call os) (s : State) (f : ScratchSlot os.profile j) (x : Address) :
    bytes (spill c s j x).mem = Registered.put (bytes s.mem) (slot c.d.b os.profile j) x.toNat :=
  putView s.mem _ _ (f.top c.d)

theorem spillRead (c : Call os) (s : State) (f : ScratchSlot os.profile j) (x : Address) :
    readLE (bytes (spill c s j x).mem) (slot c.d.b os.profile j).toNat 8 = x.toNat := by
  rw [spillView c s f]
  exact putRead x.isLt

theorem Ready.spilled (h : Ready c data s) (f : ScratchSlot os.profile j) (x : Address) :
    Ready c data (spill c s j x) := by
  have view : View c data 12 (spill c s j x) := by
    unfold View
    rw [spillView c s f]
    apply h.view.spill f.fit
    exact fun i hi => f.apart i (Nat.lt_of_lt_of_le hi h.view.bound)
  have frameOk : Frame c (spill c s j x) :=
    h.frame.extend (Quic.StreamDropRx.ARM64.MemoryFrame.word
      (allowed := (ARM64.frame c.d.b).Contains) s.mem (slot c.d.b os.profile j) x
      (fun _ hit => HeapAlloc.Registered.offset_in
        (by rw [← frameIs os];exact (frameWithin c.d).valid c.d.valid.frame) (spillSafe c f) hit))
      (fun _ hit => .inr hit)
  exact ⟨view,frameOk.permits,frameOk,h.live,h.sp,h.vectors,h.platform⟩

theorem freeLink (c : Call os) :
    Offset c.d.b.entry 368 + (-75456) = c.d.b.release ∧
      HeapFree.Registered.returnPC c.d.freeLoad = Offset c.d.b.entry 372 :=
  freePosition (d := c.d) c.data.loaded (by cases os <;> decide +kernel)
    (by cases os <;> decide +kernel) (by cases os <;> decide)

theorem allocLink (c : Call os) :
    Offset c.d.b.entry 240 + (-75568) = c.d.b.allocator ∧
      HeapAlloc.Registered.returnPC c.d.allocLoad = Offset c.d.b.entry 244 :=
  allocPosition (d := c.d) c.data.loaded (by cases os <;> decide +kernel)
    (by cases os <;> decide +kernel) (by cases os <;> decide)


end Quic.HistoryReserve.ARM64
