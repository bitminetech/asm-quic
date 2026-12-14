import Expected.QuicSetLossTimerRFCARM64AckGate
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicSetLossTimerARM64LossStep

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (observe noCarryAdd)
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

private theorem ackOffset (s : State) : ackAddress s = ptr s 19 + 856 := by
  simp [ackAddress, spaceBase, handshakeAckOffset, BitVec.add_assoc]
  rfl

private theorem sumZero (a : Word) :
    (AddWithCarry64 a 1 false).2.z = decide (a = unset) := by
  change ((AddWithCarry64 a 1 false).1 == 0#64) = _
  rw [noCarryAdd]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold unset
  bv_omega

theorem ackGate : AckGateExpected := by
  intro base s image running pc readable
  let ack := s.mem.read64 (ackAddress s)
  let a := (s.writeReg64 (.gpr 9) ack).setPC (addr base 87)
  let b := (a.setPState (AddWithCarry64 ack 1 false).2).setPC (addr base 88)
  let t := b.setPC (addr base (if ack = unset then 89 else 107))
  have permission : s.mem.canRead (ptr s 19 + 856) 8 = true := by simpa only [ackOffset] using readable
  have zero : b.pstate.z = decide (ack = unset) := sumZero _
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_⟩
  · refine fetchedAt ⟨86, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 856))
      (by decide +kernel) ?_ (t := a) ?_ ?_
    · simp [observe, Quic.PTOPeriod.ARM64.observe, pc, ackOffset, ptr]
    · have word := Quic.Rd8.ARM64.wordLoad base s 9 19 856 permission
      change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
      rw [word]
      simp [a, ack, ackOffset, ptr, pc, State.writeReg64, State.advancePC, State.setPC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨87, by decide⟩ image running rfl
      (i := .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false)
      (by decide +kernel) rfl (t := b) ?_ ?_
    · simp [a, b, Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
        State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setPC,
        State.setPState, RegFile.read, RegFile.write, addr, BitVec.add_assoc]
    refine fetchedAt ⟨88, by decide⟩ image running rfl
      (i := .bCond .NE 76) (by decide +kernel) rfl (t := t) ?_ (.done _)
    simp only [Program.evalInst, execInstWithSvc, ConditionHolds, zero]
    by_cases absent : ack = unset <;>
      simp [absent, t, b, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
  · intro reg distinct
    have different : reg ≠ 9#5 := distinct
    simp [t, b, a, ptr, State.setPC, State.setPState, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, different]

end Quic.SetLossTimer.RFC9002.ARM64
