import Expected.QuicRangeInsertRISCV64Exit
import Proofs.QuicRangeInsertRISCV64Entry

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
theorem exit : ExitExpected := by
  intro c s p plat before cap pn
  let dst := slotAddr c.space p.index.toNat
  have done : p.cursor.toNat ≤ p.index.toNat := by
    rw [before.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_refl _
  have shiftEq : (p.index <<< (4 : Nat)) + p.first = dst := by
    rw [shiftedIndex, before.first]
    exact BitVec.add_comm _ _
  have loDst : SpaceWord c.space dst := by simpa [dst] using rangeWord c p.index.toNat cap 0 (.inl rfl)
  have hiDst : SpaceWord c.space (dst+8) := rangeWord c p.index.toNat cap 8 (.inr rfl)
  let s₁ := put (put (put s .nextPC (c.addr 36)) .nextPC (c.addr 62)) .PC (c.addr 62)
  let s₂ := advance s₁ (c.addr 66) .x16 (p.index <<< (4 : Nat))
  let s₃ := advance s₂ (c.addr 68) .x16 dst
  let s₄ := put (patchWord (put s₃ .nextPC (c.addr 72)) (c.physical dst) (packet c)) .PC (c.addr 72)
  let s₅ := put (patchWord (put s₄ .nextPC (c.addr 76)) (c.physical (dst+8)) (packet c)) .PC (c.addr 76)
  let s₆ := advance s₅ (c.addr 78) .x13 (p.count+1)
  let s₇ := put (patchWord (put s₆ .nextPC (c.addr 80)) (c.physical (c.space+72)) (p.count+1)) .PC (c.addr 80)
  let p₂ := {p with address := p.index <<< (4 : Nat)}
  let p₃ := {p with address := dst}
  let p₆ := {p₃ with count := p.count+1}
  have l₁ : Live c s₁ := pcLive c (stagedLive c (stagedLive c before.live _) _) _
  have l₂ : Live c s₂ := advanceLive c l₁ _ _ _ (by simp [ScratchRegister])
  have l₃ : Live c s₃ := advanceLive c l₂ _ _ _ (by simp [ScratchRegister])
  have l₄ : Live c s₄ := pcLive c (wordLive c plat (stagedLive c l₃ _) dst (packet c) loDst) _
  have l₅ : Live c s₅ := pcLive c (wordLive c plat (stagedLive c l₄ _) (dst+8) (packet c) hiDst) _
  have l₆ : Live c s₆ := advanceLive c l₅ _ _ _ (by simp [ScratchRegister])
  have l₇ : Live c s₇ := pcLive c (wordLive c plat (stagedLive c l₆ _) _ _ (.inl rfl)) _
  have k₁ : ScalarRegisters p s₁ := movePC _ _ before.regs _ _
  have k₂ : ScalarRegisters p₂ s₂ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₁
    constructor <;> simp [p₂,s₂,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₃ : ScalarRegisters p₃ s₃ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₂
    constructor <;> simp [p₃,p₂,s₃,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₅ : ScalarRegisters p₃ s₅ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₃
    constructor <;> simp [s₅,s₄,patchWord_regs,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₆ : ScalarRegisters p₆ s₆ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₅
    constructor <;> simp [p₆,p₃,s₆,advance,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have k₇ : ScalarRegisters p₆ s₇ := by
    obtain ⟨a,b,d,e,f,g,h⟩ := k₆
    constructor <;> simp [s₇,patchWord_regs,put,Std.ExtDHashMap.get?_insert,a,b,d,e,f,g,h]
  have r₁ : retire.run s = .ok true s₁ := by
    have target : c.addr 32 + 30 = c.addr 62 := addr_add c 32 30
    have jump : scalarNext p (c.addr 32) 32 = c.addr 62 := by
      simp only [scalarNext, if_pos done, target]
    simpa only [scalarAfter, if_pos done, target, s₁] using
      scalarAt c plat s p 32 4 62 before.live before.regs before.pc (by decide) (by decide) (by decide) rfl jump
  have r₂ : retire.run s₁ = .ok true s₂ :=
    scalarAt c plat s₁ p 62 4 66 l₁ k₁ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 62 4)
  have r₃ : retire.run s₂ = .ok true s₃ := by
    simpa only [scalarAfter, p₂, shiftEq, s₃, advance] using
      scalarAt c plat s₂ p₂ 66 2 68 l₂ k₂ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 66 2)
  have pn₃ : s₃.regs.get? .x12 = some (packet c) := by
    simp [s₃,s₂,s₁,advance,put,Std.ExtDHashMap.get?_insert,pn]
  have pn₄ : s₄.regs.get? .x12 = some (packet c) := by
    simp [s₄,patchWord_regs,put,Std.ExtDHashMap.get?_insert,pn₃]
  have ptr₄ : s₄.regs.get? .x16 = some dst := by
    have h : s₃.regs.get? .x16 = some dst := k₃.address
    simp [s₄,patchWord_regs,put,Std.ExtDHashMap.get?_insert,h]
  have r₄ : retire.run s₃ = .ok true s₄ := by
    have h := write_step c plat s₃ dst (packet c) 68 4 .x16 .x12 0 rfl rfl l₃ (read_put _ _ _)
      rfl (by decide) (by decide) k₃.address (by decide) pn₃ (by decide) (by simpa using loDst)
    rw [show dst + (0 : Address) = dst from BitVec.add_zero _] at h
    exact h
  have r₅ : retire.run s₄ = .ok true s₅ :=
    write_step c plat s₄ dst (packet c) 72 4 .x16 .x12 8 rfl rfl l₄ (read_put _ _ _)
      rfl (by decide) (by decide) ptr₄ (by decide) pn₄ (by decide) hiDst
  have r₆ : retire.run s₅ = .ok true s₆ :=
    scalarAt c plat s₅ p₃ 76 2 78 l₅ k₅ (read_put _ _ _) (by decide) (by decide) (by decide) rfl (addr_add c 76 2)
  have spc₆ : s₆.regs.get? .x10 = some c.space := by rw [← before.space]; exact k₆.space
  have r₇ : retire.run s₆ = .ok true s₇ :=
    write_step c plat s₆ c.space (p.count+1) 78 2 .x10 .x13 72 rfl rfl l₆ (read_put _ _ _)
      rfl (by decide) (by decide) spc₆ (by decide) k₆.count (by decide) (.inl rfl)
  obtain ⟨t, run, returned, mem⟩ := terminal c p₆ s₇ false plat l₇ k₇ (read_put _ _ _) before.linkAligned
  refine ⟨t, ?_, returned, mem⟩
  refine trace_cons 32 _ (by decide) r₁ before.pc rfl ?_
  refine trace_cons 62 _ (by decide) r₂ (read_put _ _ _) rfl ?_
  refine trace_cons 66 _ (by decide) r₃ (read_put _ _ _) rfl ?_
  refine trace_cons 68 _ (by decide) r₄ (read_put _ _ _) ?_ ?_
  · simp [observe, k₃.address, p₃, dst]
  refine trace_cons 72 _ (by decide) r₅ (read_put _ _ _) ?_ ?_
  · simp [observe, ptr₄, dst]
  refine trace_cons 76 _ (by decide) r₆ (read_put _ _ _) rfl ?_
  exact trace_cons 78 _ (by decide) r₇ (read_put _ _ _) (by simp [observe, spc₆]) run

end Quic.RangeInsert.RISCV64
