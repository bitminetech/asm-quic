import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Transfer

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

theorem enterCopy {data next : Bytes} {dest cap i : Nat} (it : Iteration c.d dest i data next)
    (h : Invariant c (.copying dest cap i) data s) :
    ∃ t, At c next 80 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (cpu c.d.key 75 none :: recordEvents (os := os) c.d dest i) t := by
  obtain ⟨ready,pc,regs⟩ := h
  have left : reg s 10 ≠ 0 := by
    rw [show reg s 10 = BitVec.ofNat 64 (c.d.key.g.count - i) from regs.2.2.2.2.2.2.2.2]
    exact it.positive
  have route : Route c s [cpu c.d.key 75 none] s.advancePC := by
    refine tick (i := 75) (op := .cbz .W64 false (.gpr 10) 36)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = Event.caller (address c.d.b.entry 75) none
      rw [pc];rfl
    · change (if reg s 10 == 0 then s.setPC (s.pc+36) else s.advancePC) = _
      simp only [beq_iff_eq,left,if_false]
  have front : At c data 76 s.advancePC := by
    refine ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
    change s.pc + 4 = _
    rw [pc];change Offset c.d.b.entry 300 + 4 = Offset c.d.b.entry 304
    unfold Offset;bv_omega
  obtain ⟨t,ht,rt,path⟩ := copyData (cap := cap) it front regs
  exact ⟨t,ht,rt,route.cons path⟩


end Quic.HistoryReserve.ARM64
