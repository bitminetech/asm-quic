import Models.QuicFrameAckARM64Delay
import Proofs.QuicFrameAck

namespace Quic.FrameAck.ARM64Delay

open Arm64

set_option linter.unusedSimpArgs false

private abbrev g (r : Nat) : Reg := .gpr (BitVec.ofNat 5 r)
private def ins1 : Instr := .dataProc2 .W64 .LSLV (g 11) (g 9) (g 10)
private def ins2 : Instr := .dataProc2 .W64 .LSRV (g 12) (g 11) (g 10)
private def ins3 : Instr := .addSubShift .W64 .SUBS .xzr (g 12) (g 9) .LSL 0
private def ins4 : Instr := .condSelect .W64 .CSINV (g 9) (g 11) .xzr .EQ

private theorem fetch (pc : Word) (m : Memory) (image : Image pc m)
    (i : Fin words.length) (ins : Instr) (dec : decode words[i.val] = some ins) :
    (program pc).fetchMem m (pc + BitVec.ofNat 64 (4 * i.val)) = some ins := by
  obtain ⟨align, permission, bytes⟩ := image.atWord i
  simp only [program, Program.fetchMem, align, permission, bytes, dec, Bool.not_true]
  rfl

private def put (s : State) (n : Nat) (v : Word) : State :=
  (s.writeReg64 (g n) v).advancePC

private def flags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem zeroFlag (a b : Word) : (flags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem scaleFetched (s : State) (running : s.status = .Running)
    (image : Image s.pc s.mem) (exp : (reg s 10).toNat ≤ 20) :
    ∃ t, Fetched (program s.pc) 4 s t ∧
      t.pc = s.pc + 16 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      (reg t 9).toNat = delayMicros (reg s 9).toNat (reg s 10).toNat := by
  let count := (reg s 10).toNat
  let raw := reg s 9
  let shifted := raw <<< count
  let reversed := shifted >>> count
  let a := put s 11 shifted
  let b := put a 12 reversed
  let c := (b.setPState (flags reversed raw)).advancePC
  let value := if reversed = raw then shifted else (-1 : Word)
  let d := put c 9 value
  have hcount : (reg s 10).toNat % 64 = count := Nat.mod_eq_of_lt (by omega)
  have eval1 : (program s.pc).evalInst ins1 s = a := by
    simp [ins1, put, g, a, shifted, raw, Program.evalInst, execInstWithSvc, execDataProc2,
      shift64, State.readReg, State.writeReg]
    change (s.writeReg64 (.gpr 11) (raw <<< ((reg s 10).toNat % 64))).advancePC = _
    rw [hcount]
    rfl
  have eval2 : (program s.pc).evalInst ins2 a = b := by
    have countA : reg a 10 = reg s 10 := by
      simp [a, put, g, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write]
    have shiftedA : reg a 11 = shifted := by
      simp [a, put, g, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write]
    change (program s.pc).evalInst (.dataProc2 .W64 .LSRV (.gpr 12) (.gpr 11) (.gpr 10)) a = b
    simp [put, g, b, reversed, Program.evalInst, execInstWithSvc, execDataProc2,
      shift64, State.readReg, State.writeReg]
    change (a.writeReg64 (.gpr 12) (reg a 11 >>> ((reg a 10).toNat % 64))).advancePC = _
    rw [countA, shiftedA, hcount]
    rfl
  have eval3 : (program s.pc).evalInst ins3 b = c := by
    have reversedB : reg b 12 = reversed := by
      simp [b, put, g, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write]
    have rawB : reg b 9 = raw := by
      simp [raw, b, a, put, g, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write]
    change (program s.pc).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 9) .LSL 0) b = c
    simp [c, flags, Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg,
      State.writeReg, State.writeReg64, shiftVal, shift64, evalAddSub]
    change (b.setPState (flags (reg b 12) (reg b 9))).advancePC = _
    rw [reversedB, rawB]
    rfl
  have eval4 : (program s.pc).evalInst ins4 c = d := by
    have shiftedC : reg c 11 = shifted := by
      simp [c, b, a, put, g, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, State.setPState]
    change (program s.pc).evalInst (.condSelect .W64 .CSINV (.gpr 9) (.gpr 11) .xzr .EQ) c = d
    have z : c.pstate.z = decide (reversed = raw) := zeroFlag _ _
    by_cases h : reversed = raw <;>
      simp [d, put, g, value, Program.evalInst, execInstWithSvc, execCondSelect, State.readReg,
        State.writeReg, State.readReg64, ConditionHolds, z, h]
    change (c.writeReg64 (.gpr 9) (reg c 11)).advancePC = _
    rw [shiftedC]
    rfl
  have pc2 : a.pc = s.pc + 4 := rfl
  have pc3 : b.pc = s.pc + 8 := by
    change s.pc + 4 + 4 = s.pc + 8
    simp [BitVec.add_assoc]
  have pc4 : c.pc = s.pc + 12 := by
    change b.pc + 4 = s.pc + 12
    simp [pc3, BitVec.add_assoc]
  have f1 : (program s.pc).fetchMem s.mem s.pc = some ins1 := by
    simpa using fetch s.pc s.mem image ⟨0, by decide⟩ ins1 (by decide +kernel)
  have f2 : (program s.pc).fetchMem a.mem a.pc = some ins2 := by
    rw [pc2, show a.mem = s.mem by rfl]
    exact fetch s.pc s.mem image ⟨1, by decide⟩ ins2 (by decide +kernel)
  have f3 : (program s.pc).fetchMem b.mem b.pc = some ins3 := by
    rw [pc3, show b.mem = s.mem by rfl]
    exact fetch s.pc s.mem image ⟨2, by decide⟩ ins3 (by decide +kernel)
  have f4 : (program s.pc).fetchMem c.mem c.pc = some ins4 := by
    rw [pc4, show c.mem = s.mem by rfl]
    exact fetch s.pc s.mem image ⟨3, by decide⟩ ins4 (by decide +kernel)
  refine ⟨d, ?_, ?_, running, rfl, rfl, ?_⟩
  · apply Fetched.step running f1
    rw [eval1]
    apply Fetched.step (show a.status = .Running from running) f2
    rw [eval2]
    apply Fetched.step (show b.status = .Running from running) f3
    rw [eval3]
    apply Fetched.step (show c.status = .Running from running) f4
    rw [eval4]
    exact Fetched.done _
  · change c.pc + 4 = s.pc + 16
    simp [pc4, BitVec.add_assoc]
  · have result : reg d 9 = value := by
      simp [d, put, g, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write]
    rw [result]
    have equiv : value.toNat = if reversed = raw then shifted.toNat else wordMax := by
      by_cases h : reversed = raw <;> simp [value, h, wordMax]
    rw [equiv]
    exact Proof.saturatingShift raw count exp

end Quic.FrameAck.ARM64Delay
