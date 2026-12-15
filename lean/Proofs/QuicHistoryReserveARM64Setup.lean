import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Step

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

variable {data : Bytes} {dest cap : Nat}

def set (s : State) (i : BitVec 5) (v : Address) := s.writeReg64 (.gpr i) v

theorem moveReg (base : Address) (s : State) (d r : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr r) .LSL 0) s =
    (set s d (reg s r)).advancePC := by
  simp [program,Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,set,reg,HeapAlloc.ARM64.reg]

theorem setupCopy (h : Invariant c (.setup dest cap) data s) :
    Reaches c s .setup (.copying dest cap 0) data := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r27,r21,r22,r24,r26,r23,r25,r9⟩ := regs
  let t := (set s 10 (reg s 24)).advancePC
  have route : Route c s (events os c.d.key .setup) t := by
    refine tick (i := 74) (op := .logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 24) .LSL 0)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial
      (moveReg _ s 10 24)
    change Event.caller s.pc none = Event.caller (address c.d.b.entry 74) none
    rw [pc];rfl
  refine finishBlock ?_ route trivial
  refine ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_,?_⟩
  · change s.pc + 4 = Offset c.d.b.entry 300
    rw [pc];change Offset c.d.b.entry 296 + 4 = _
    unfold Offset;bv_omega
  · simp only [Registers,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    exact ⟨r27,r21,r22,r24,r26,r23,r25,r9,r24⟩


end Quic.HistoryReserve.ARM64
