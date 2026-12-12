import Expected.QuicIdleResetX86_64Cap
import Proofs.QuicIdleResetX86_64Select

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem clamp_equal : ClampExpected := by
  intro timer base s ip live image can
  let u := move s .rax finite (address base (timer.clampPC+7))
  let t := u.setRip (address base timer.nextPC)
  have dec1 : decode (byteImage.drop timer.clampPC) = some ⟨.mov .q (.reg .rax) (.imm finite), 7⟩ := by
    cases timer <;> rfl
  have dec2 : decode (byteImage.drop (timer.clampPC+7)) = some ⟨.jmp (.rel 7), 2⟩ := by
    cases timer <;> rfl
  have lo : timer.clampPC < 2^64 := by cases timer <;> decide
  have hi : timer.clampPC+7 < 2^64 := by cases timer <;> decide
  have endPC : address base (timer.clampPC+7)+2#64+7#64 = address base timer.nextPC := by
    have eq : timer.clampPC+7+2+7 = timer.nextPC := by cases timer <;> decide
    rw [sumAddr, sumAddr, eq]
  have e1 := fetched base timer.clampPC s u ⟨.mov .q (.reg .rax) (.imm finite), 7⟩ _
    image live ip dec1 lo (by change (s.rip, none, none) = plain base timer.clampPC; rw [ip]; rfl)
    (by rw [immediateMove s .rax finite 7 live, ip, sumAddr])
  have e2 := fetched base (timer.clampPC+7) u t ⟨.jmp (.rel 7), 2⟩ (plain base (timer.clampPC+7))
    image live rfl dec2 hi rfl (by
      have safe : canonical (u.rip + 2#64 + 7#64) = true := by
        change canonical (address base (timer.clampPC+7)+2#64+7#64) = true
        rwa [endPC]
      exact (unconditional u 7 live safe).trans (congrArg u.setRip endPC))
  exact ⟨t, append e1 e2, rfl, rfl, rfl⟩

private theorem compareDisabled (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm disabled), 4⟩ s =
      compare s s.regs.rax disabled (s.rip + 4#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q, Regs.get]

theorem cap_equal : CapExpected := by
  intro timer base s ip live image can
  let u := compare s s.regs.rax disabled (address base (timer.comparePC+4))
  have dec1 : decode (byteImage.drop timer.comparePC) = some ⟨.bin .cmp .q (.reg .rax) (.imm disabled), 4⟩ := by
    cases timer <;> rfl
  have dec2 : decode (byteImage.drop (timer.comparePC+4)) = some ⟨.jcc .ne 16, 2⟩ := by
    cases timer <;> rfl
  have lo : timer.comparePC < 2^64 := by cases timer <;> decide
  have hi : timer.comparePC+4 < 2^64 := by cases timer <;> decide
  have e1 := fetched base timer.comparePC s u ⟨.bin .cmp .q (.reg .rax) (.imm disabled), 4⟩
    (plain base timer.comparePC) image live ip dec1 lo
    (by change (s.rip, none, none) = _; rw [ip]; rfl) (by rw [compareDisabled _ live, ip, sumAddr])
  have flag : Cc.eval .ne u.flags = !(decide (s.regs.rax = disabled)) := by
    exact congrArg Bool.not (zero s.regs.rax disabled s.flags)
  by_cases h : s.regs.rax = disabled
  · let v := u.setRip (address base timer.clampPC)
    have no : Cc.eval .ne u.flags = false := by simp only [flag, h, decide_true, Bool.not_true]
    have pc : timer.comparePC+4+2 = timer.clampPC := by cases timer <;> decide
    have e2 := fetched base (timer.comparePC+4) u v ⟨.jcc .ne 16, 2⟩ (plain base (timer.comparePC+4))
      image live rfl dec2 hi rfl
      (by
        refine (jumpSkip u .ne 16 live no).trans ?_
        exact congrArg u.setRip ((sumAddr base (timer.comparePC+4) 2).trans (congrArg (address base) pc)))
    obtain ⟨t, hrun, ht, hv, hf⟩ := clamp_equal timer base v rfl live image can
    exact ⟨t, by unfold Timer.capTrace; rw [if_pos h]; have path := append e1 (append e2 hrun); exact path, ht,
      by rw [hv]; simp only [reserveDisabled, h, if_true], hf⟩
  · let t := u.setRip (address base timer.nextPC)
    have yes : Cc.eval .ne u.flags = true := by simp only [flag, h, decide_false, Bool.not_false]
    have pc : timer.comparePC+4+2+16 = timer.nextPC := by cases timer <;> decide
    have endPC : u.rip + 2#64 + (↑(16 : Int) : Word) = address base timer.nextPC := by
      change address base (timer.comparePC+4) + BitVec.ofNat 64 2 + BitVec.ofNat 64 16 = _
      rw [sumAddr, sumAddr, pc]
    have safe : canonical (u.rip + 2#64 + (↑(16 : Int) : Word)) = true := endPC.symm ▸ can
    have e2 := fetched base (timer.comparePC+4) u t ⟨.jcc .ne 16, 2⟩ (plain base (timer.comparePC+4))
      image live rfl dec2 hi rfl ((jumpTake u .ne 16 live yes safe).trans (congrArg u.setRip endPC))
    exact ⟨t, by unfold Timer.capTrace; rw [if_neg h]; have path := append e1 e2; exact path, rfl,
      by change s.regs.rax = _; simp only [reserveDisabled, h, if_false], rfl⟩

theorem disabled_equal : DisabledExpected := by
  intro timer base s ip live image
  let t := move s .rax disabled (address base timer.nextPC)
  have dec : decode (byteImage.drop timer.disabledPC) = some ⟨.mov .q (.reg .rax) (.imm disabled), 7⟩ := by
    cases timer <;> rfl
  have lo : timer.disabledPC < 2^64 := by cases timer <;> decide
  have pc : timer.disabledPC+7 = timer.nextPC := by cases timer <;> decide
  exact ⟨t, fetched base timer.disabledPC s t ⟨.mov .q (.reg .rax) (.imm disabled), 7⟩ _
    image live ip dec lo (by change (s.rip, none, none) = plain base timer.disabledPC; rw [ip]; rfl)
    (by rw [immediateMove s .rax disabled 7 live, ip, sumAddr, pc]), rfl, rfl, rfl⟩

end Quic.IdleReset.X86_64
