import Expected.QuicIdleResetRISCV64Threshold
import Proofs.QuicIdleResetRISCV64Read

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem pureStep (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (ins : instruction) (rd : Register)
    (value : RegisterType rd) (catalog : words[j]? = some (word,ins))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (obs : observe s ins = some (address c.base (4 * j),none,none))
    (effect : (execute ins).run (staged c s j) = .ok (.Retire_Success ()) (put (staged c s j) rd value))
    (notNext : .nextPC ≠ rd) (changed : ¬preserved rd) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j rd value) ∧
      Frame c (doneReg c s j rd value) := by
  let z := staged c s j
  let after := put z rd value
  have cpu := e.cpu s frame
  have next : after.regs.get? .nextPC = some (address c.base (4 * j + 4)) :=
    (read_put_other _ _ _ _ notNext).trans (read_put _ _ _)
  exact ⟨fetched_word c.mapping s after c.base j _ _ _ catalog pc (codeEven c e j)
    (e.fetch s frame j _ catalog) cpu.1 cpu.2 obs effect next,
    frameReg (frameReg (frameReg frame .nextPC _ (by simp [preserved, ScratchRegister])) rd value changed)
      .PC _ (by simp [preserved, ScratchRegister])⟩

private theorem slli (s : RAMMachine) (value : Word) (read : (rX_bits (r 7)).run s = .ok value s) :
    (execute_SHIFTIOP 13 (r 7) (r 7) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x7 (value <<< 13)) := by
  simp only [execute_SHIFTIOP, run_bind, run_pure, read]
  rfl

private theorem atValue (c : Invocation) (s : RAMMachine) (j : Nat) (value : Word) :
    (doneReg c s j .x7 value).regs.get? .x7 = some value := by
  simp (disch := decide) only [doneReg, read_put_other, read_put]

private theorem stageRead (c : Invocation) (s : RAMMachine) (j : Nat) (v : Word)
    (h : s.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run (staged c s j) = .ok v (staged c s j) := by
  have hv : (staged c s j).regs.get? .x7 = some v := (read_put_other _ _ _ _ (by decide)).trans h
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read (staged c s j) .x7 v hv

private theorem plainLui (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (pc : s.regs.get? .PC = some (address c.base (4 * j))) (word : BitVec 32)
    (catalog : words[j]? = some (word,.UTYPE (67109,r 7,.LUI))) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j .x7 0x10625000) ∧
      Frame c (doneReg c s j .x7 0x10625000) := by
  have obs : observe s (.UTYPE (67109,r 7,.LUI)) = some (address c.base (4 * j),none,none) := by
    simp [observe, pc]
  exact pureStep c e s frame j word _ .x7 0x10625000 catalog pc obs (by rfl)
    (by decide) (by simp [preserved,ScratchRegister])

private theorem plainAdd (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (pc : s.regs.get? .PC = some (address c.base (4 * j))) (word : BitVec 32)
    (imm : BitVec 12) (v : Word) (catalog : words[j]? = some (word,.ITYPE (imm,r 7,r 7,.ADDI)))
    (h : s.regs.get? .x7 = some v) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j .x7 (v + imm.signExtend 64)) ∧
      Frame c (doneReg c s j .x7 (v + imm.signExtend 64)) := by
  have obs : observe s (.ITYPE (imm,r 7,r 7,.ADDI)) = some (address c.base (4 * j),none,none) := by
    simp [observe, pc]
  have effect : (execute_ITYPE imm (r 7) (r 7) .ADDI).run (staged c s j) =
      .ok (.Retire_Success ()) (put (staged c s j) .x7 (v + imm.signExtend 64)) :=
    add_immediate imm (r 7) (r 7) v (stageRead c s j v h) rfl
  exact pureStep c e s frame j word _ .x7 _ catalog pc obs effect
    (by decide) (by simp [preserved,ScratchRegister])

private theorem plainShift (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (pc : s.regs.get? .PC = some (address c.base (4 * j))) (word : BitVec 32)
    (v : Word) (catalog : words[j]? = some (word,.SHIFTIOP (13,r 7,r 7,.SLLI)))
    (h : s.regs.get? .x7 = some v) :
    Fetched s [(address c.base (4 * j),none,none)] (doneReg c s j .x7 (v <<< 13)) ∧
      Frame c (doneReg c s j .x7 (v <<< 13)) := by
  have obs : observe s (.SHIFTIOP (13,r 7,r 7,.SLLI)) = some (address c.base (4 * j),none,none) := by
    simp [observe, pc]
  exact pureStep c e s frame j word _ .x7 _ catalog pc obs (slli _ v (stageRead c s j v h))
    (by decide) (by simp [preserved,ScratchRegister])

theorem threshold_equal : ThresholdExpected := by
  intro c e s start range frame pc
  let s0 := s
  have f0 : Frame c s0 := frame
  have pc0 : s0.regs.get? .PC = some (address c.base (4 * (start + 0))) := pc
  have decode0 : words[start + 0]? = some (0x106253b7, .UTYPE (67109,r 7,.LUI)) := by
    rcases range with rfl|rfl <;> rfl
  obtain ⟨h0, f1⟩ := plainLui c e s0 f0 (start + 0) pc0 0x106253b7 decode0
  let s1 := doneReg c s0 (start + 0) .x7 0x10625000
  have pc1 : s1.regs.get? .PC = some (address c.base (4 * (start + 1))) := by
    have eq : 4 * (start + 0) + 4 = 4 * (start + 1) := by omega
    change s1.regs.get? .PC = some (address c.base (4 * (start + 1)))
    rw [← eq]
    exact read_put _ _ _
  have decode1 : words[start + 1]? = some (0xdd338393, .ITYPE (-557,r 7,r 7,.ADDI)) := by
    rcases range with rfl|rfl <;> rfl
  obtain ⟨h1, f2⟩ := plainAdd c e s1 f1 (start + 1) pc1 0xdd338393 (-557) 0x10625000 decode1 (atValue c s0 (start + 0) _)
  let s2 := doneReg c s1 (start + 1) .x7 0x10624dd3
  have pc2 : s2.regs.get? .PC = some (address c.base (4 * (start + 2))) := by
    have eq : 4 * (start + 1) + 4 = 4 * (start + 2) := by omega
    change s2.regs.get? .PC = some (address c.base (4 * (start + 2)))
    rw [← eq]
    exact read_put _ _ _
  have decode2 : words[start + 2]? = some (0x00d39393, .SHIFTIOP (13,r 7,r 7,.SLLI)) := by
    rcases range with rfl|rfl <;> rfl
  obtain ⟨h2, f3⟩ := plainShift c e s2 f2 (start + 2) pc2 0x00d39393 0x10624dd3 decode2 (atValue c s1 (start + 1) _)
  let s3 := doneReg c s2 (start + 2) .x7 0x20c49ba6000
  have pc3 : s3.regs.get? .PC = some (address c.base (4 * (start + 3))) := by
    have eq : 4 * (start + 2) + 4 = 4 * (start + 3) := by omega
    change s3.regs.get? .PC = some (address c.base (4 * (start + 3)))
    rw [← eq]
    exact read_put _ _ _
  have decode3 : words[start + 3]? = some (0xe3538393, .ITYPE (-459,r 7,r 7,.ADDI)) := by
    rcases range with rfl|rfl <;> rfl
  obtain ⟨h3, f4⟩ := plainAdd c e s3 f3 (start + 3) pc3 0xe3538393 (-459) 0x20c49ba6000 decode3 (atValue c s2 (start + 2) _)
  let s4 := doneReg c s3 (start + 3) .x7 0x20c49ba5e35
  have pc4 : s4.regs.get? .PC = some (address c.base (4 * (start + 4))) := by
    have eq : 4 * (start + 3) + 4 = 4 * (start + 4) := by omega
    change s4.regs.get? .PC = some (address c.base (4 * (start + 4)))
    rw [← eq]
    exact read_put _ _ _
  have decode4 : words[start + 4]? = some (0x00d39393, .SHIFTIOP (13,r 7,r 7,.SLLI)) := by
    rcases range with rfl|rfl <;> rfl
  obtain ⟨h4, f5⟩ := plainShift c e s4 f4 (start + 4) pc4 0x00d39393 0x20c49ba5e35 decode4 (atValue c s3 (start + 3) _)
  let s5 := doneReg c s4 (start + 4) .x7 0x4189374bc6a000
  have pc5 : s5.regs.get? .PC = some (address c.base (4 * (start + 5))) := by
    have eq : 4 * (start + 4) + 4 = 4 * (start + 5) := by omega
    change s5.regs.get? .PC = some (address c.base (4 * (start + 5)))
    rw [← eq]
    exact read_put _ _ _
  have decode5 : words[start + 5]? = some (0x7ef38393, .ITYPE (2031,r 7,r 7,.ADDI)) := by
    rcases range with rfl|rfl <;> rfl
  obtain ⟨h5, f6⟩ := plainAdd c e s5 f5 (start + 5) pc5 0x7ef38393 2031 0x4189374bc6a000 decode5 (atValue c s4 (start + 4) _)
  let s6 := doneReg c s5 (start + 5) .x7 0x4189374bc6a7ef
  have pc6 : s6.regs.get? .PC = some (address c.base (4 * (start + 6))) := by
    have eq : 4 * (start + 5) + 4 = 4 * (start + 6) := by omega
    change s6.regs.get? .PC = some (address c.base (4 * (start + 6)))
    rw [← eq]
    exact read_put _ _ _
  have steps := join h0 (join h1 (join h2 (join h3 (join h4 h5))))
  refine ⟨s6, steps, f6, rfl, pc6, atValue c s5 (start + 5) _, ?_⟩
  intro reg noPC noNext noT2
  simp (disch := assumption) only [s6, s5, s4, s3, s2, s1, s0, doneReg, staged, read_put_other]

end Quic.IdleReset.RISCV64
