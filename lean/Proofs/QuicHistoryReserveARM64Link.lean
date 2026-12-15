import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Stack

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

variable {data : Bytes}

def invoke (s : State) (dest link : Address) := (s.writeReg64 .lr link).setPC dest

theorem blAt {j : Nat} {o dest link : Address} (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .bl o) (target : address c.d.b.entry j + o = dest)
    (ret : link = address c.d.b.entry (j+1)) :
    Route c s [cpu c.d.key j none] (invoke s dest link) ∧
    Ready c data (invoke s dest link) := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change invoke s (s.pc + o) (s.pc+4) = _
    have next : address c.d.b.entry j + 4 = address c.d.b.entry (j+1) := by
      simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl
    rw [h.2,target,next,ret]

theorem freeCall (h : At c data 92 s) :
    Route c s [cpu c.d.key 92 none] (invoke s c.d.b.release (HeapFree.Registered.returnPC c.d.freeLoad)) ∧
    Ready c data (invoke s c.d.b.release (HeapFree.Registered.returnPC c.d.freeLoad)) :=
  blAt h (by decide) (by decide +kernel) (freeLink c).1 (freeLink c).2

theorem allocCall (h : At c data 60 s) :
    Route c s [cpu c.d.key 60 none] (invoke s c.d.b.allocator (HeapAlloc.Registered.returnPC c.d.allocLoad)) ∧
    Ready c data (invoke s c.d.b.allocator (HeapAlloc.Registered.returnPC c.d.allocLoad)) :=
  blAt h (by decide) (by decide +kernel) (allocLink c).1 (allocLink c).2


end Quic.HistoryReserve.ARM64
