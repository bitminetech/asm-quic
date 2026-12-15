import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Setup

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


theorem finishCopy {data : Bytes} {dest cap : Nat}
    (h : Invariant c (.copying dest cap (retained c.d.a).length) data s) :
    Reaches c s .finish (.publishing dest cap) data := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_,_,left⟩ := regs
  have countEq : c.d.key.g.count = (retained c.d.a).length := (scanCount c.d.l).1
  simp only [countEq,Nat.sub_self] at left
  have route : Route c s (events os c.d.key .finish) (s.setPC (Offset c.d.b.entry 336)) := by
    refine tick (i := 75) (op := .cbz .W64 false (.gpr 10) 36)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = Event.caller (address c.d.b.entry 75) none
      rw [pc];rfl
    · change (if reg s 10 == 0 then s.setPC (s.pc+36) else s.advancePC) = _
      simp only [left,beq_self_eq_true,if_true,pc]
      change s.setPC (Offset c.d.b.entry 300 + 36) = _
      unfold Offset;rw [BitVec.add_assoc];rfl
  refine finishBlock ?_ route trivial
  exact ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,
    rfl,r₁,r₂,r₃,r₄,r₅,r₆⟩


end Quic.HistoryReserve.ARM64
