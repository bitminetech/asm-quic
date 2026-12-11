import Expected.QuicTPIntX86_64CallPrefix
import Proofs.QuicTPIntX86_64CallPrefix
import Proofs.QuicTPIntX86_64Staging

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem nonoverlapWord (m : Mem) (base value : Val) (a b : Nat)
    (sep : a+8 ≤ b ∨ b+8 ≤ a) (small : a+8 ≤ 168 ∧ b+8 ≤ 168) :
    (m.writeSize .q (address base b) value).readSize .q (address base a) =
      m.readSize .q (address base a) := by
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  apply writeOutside
  intro j hj
  change j < 8 at hj
  change address (address base a) i ≠ address (address base b) j
  rw [combineAddress, combineAddress]
  exact address_distinct_offsets _ _ _ (by omega) (by omega) (by omega)

private theorem readCallSlot (m : Mem) (p v : Val) (i : Nat) (lo : 8 ≤ i) (hi : i+8 ≤ 168) :
    (m.writeSize .q p v).readSize .q (address p i) = m.readSize .q (address p i) := by
  have zero : address p 0 = p := by simp [address]
  simpa only [zero] using nonoverlapWord m p v i 0 (by omega) (by omega)

private theorem savesByOffset (s : Cpu) :
    saves s = [
      (address (stackBase s) 152,s.regs.rbx),
      (address (stackBase s) 144,s.regs.rbp),
      (address (stackBase s) 136,s.regs.r12),
      (address (stackBase s) 128,s.regs.r13),
      (address (stackBase s) 120,s.regs.r14),
      (address (stackBase s) 112,s.regs.r15)] := by
  simp [saves,preserved,List.zipIdx,Regs.get]
  unfold stackBase address
  congr 2 <;> bv_omega

theorem width_saved_registers (base : Val) (s : Cpu) (h : (s.mem.readSize .q s.regs.rsi).toNat < 2^62) :
    let m := widthReturnMem base s h
    m.readSize .q (address (stackBase s) 152) = s.regs.rbx ∧
    m.readSize .q (address (stackBase s) 144) = s.regs.rbp ∧
    m.readSize .q (address (stackBase s) 136) = s.regs.r12 ∧
    m.readSize .q (address (stackBase s) 128) = s.regs.r13 ∧
    m.readSize .q (address (stackBase s) 120) = s.regs.r14 ∧
    m.readSize .q (address (stackBase s) 112) = s.regs.r15 := by
  dsimp only [widthReturnMem]
  have width : widthPointer s = address (stackBase s) 64 := rfl
  rw [width,savesByOffset]
  dsimp only [writeWords,List.foldl]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [nonoverlapWord _ _ _ 152 64 (by decide) (by decide),
      readCallSlot _ _ _ 152 (by decide) (by decide),
      nonoverlapWord _ _ _ 152 112 (by decide) (by decide),
      nonoverlapWord _ _ _ 152 120 (by decide) (by decide),
      nonoverlapWord _ _ _ 152 128 (by decide) (by decide),
      nonoverlapWord _ _ _ 152 136 (by decide) (by decide),
      nonoverlapWord _ _ _ 152 144 (by decide) (by decide), read_write_word]
  · rw [nonoverlapWord _ _ _ 144 64 (by decide) (by decide),
      readCallSlot _ _ _ 144 (by decide) (by decide),
      nonoverlapWord _ _ _ 144 112 (by decide) (by decide),
      nonoverlapWord _ _ _ 144 120 (by decide) (by decide),
      nonoverlapWord _ _ _ 144 128 (by decide) (by decide),
      nonoverlapWord _ _ _ 144 136 (by decide) (by decide), read_write_word]
  · rw [nonoverlapWord _ _ _ 136 64 (by decide) (by decide),
      readCallSlot _ _ _ 136 (by decide) (by decide),
      nonoverlapWord _ _ _ 136 112 (by decide) (by decide),
      nonoverlapWord _ _ _ 136 120 (by decide) (by decide),
      nonoverlapWord _ _ _ 136 128 (by decide) (by decide), read_write_word]
  · rw [nonoverlapWord _ _ _ 128 64 (by decide) (by decide),
      readCallSlot _ _ _ 128 (by decide) (by decide),
      nonoverlapWord _ _ _ 128 112 (by decide) (by decide),
      nonoverlapWord _ _ _ 128 120 (by decide) (by decide), read_write_word]
  · rw [nonoverlapWord _ _ _ 120 64 (by decide) (by decide),
      readCallSlot _ _ _ 120 (by decide) (by decide),
      nonoverlapWord _ _ _ 120 112 (by decide) (by decide), read_write_word]
  · rw [nonoverlapWord _ _ _ 112 64 (by decide) (by decide),
      readCallSlot _ _ _ 112 (by decide) (by decide), read_write_word]

end Quic.TPInt.X86_64
