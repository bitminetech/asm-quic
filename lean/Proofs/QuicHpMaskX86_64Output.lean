import Expected.QuicHpMaskX86_64Output
import Proofs.QuicHpMaskX86_64Call

namespace Quic.HpMask.X86_64
open X86

private theorem readWrite (m : Mem) (a b : Address) (v : BitVec 8) :
    (m.write a v).read b = if b = a then v else m.read b := by
  by_cases eq : b = a
  · subst b
    simp
  · simp [eq]

set_option linter.unusedSimpArgs false in
private theorem byte0 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64))).setWidth 8 = b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte1 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8)).setWidth 8 = b1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte2 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8) >>> 8)).setWidth 8 = b2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte3 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8) >>> 8) >>> 8)).setWidth 8 = b3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte4 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8) >>> 8) >>> 8) >>> 8)).setWidth 8 = b4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte5 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8)).setWidth 8 = b5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte6 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8)).setWidth 8 = b6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [lt, sub, outside]

private theorem byte7 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((((((((((((((((((0#64 <<< 8) ||| (b7.setWidth 64)) <<< 8) ||| (b6.setWidth 64)) <<< 8) ||| (b5.setWidth 64)) <<< 8) ||| (b4.setWidth 64)) <<< 8) ||| (b3.setWidth 64)) <<< 8) ||| (b2.setWidth 64)) <<< 8) ||| (b1.setWidth 64)) <<< 8) ||| (b0.setWidth 64)) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8)).setWidth 8 = b7 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  have sub (n : Nat) (ge : 8 ≤ n) : n + bit - 8 = (n - 8) + bit := by omega
  have outside (n : Nat) (ge : 8 ≤ n) : ¬ n + bit < 8 := by omega
  simp (disch := omega) [sub, outside]

private theorem baseEqAdd (a b : Address) : a = a + b ↔ b = 0#64 := by
  constructor
  · intro eq
    have add : a + 0#64 = a + b := by simpa only [BitVec.add_zero] using eq
    exact ((BitVec.add_right_inj a).mp add).symm
  · intro eq
    simp [eq]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
private theorem memoryCopy (m : Mem) (dst src : Address) (i : Nat) (h : i < 16) :
     ((m.writeSize .q dst (m.readSize .q src)).writeSize .q (dst + 8#64)
      (m.readSize .q (src + 8#64))).read (dst + BitVec.ofNat 64 i) =
     m.read (src + BitVec.ofNat 64 i) := by
  have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases values with eq | eq | eq | eq | eq | eq | eq | eq |
      eq | eq | eq | eq | eq | eq | eq | eq <;>
    simp only [eq, Mem.readSize, Mem.writeSize, Size.bytes, Mem.readN, Mem.writeN,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_right_inj, baseEqAdd,
      BitVec.reduceEq, BitVec.add_zero, readWrite, ↓reduceIte] <;>
    simp only [byte0, byte1, byte2, byte3, byte4, byte5, byte6, byte7]

theorem copied_bytes : ByteCopyExpected := by
  intro s live branchStatus success
  have written := (commit_mask s live branchStatus).2.2.2.2
  rw [if_pos success] at written
  rw [written]
  refine Vector.ext (xs := readBlock (memoryBytes _) s.regs.rbp)
    (ys := readBlock (memoryBytes s.mem) (s.regs.rsp + 96#64)) ?_
  intro i h
  simp only [readBlock, Vector.getElem_ofFn, memoryBytes]
  have bytes := memoryCopy s.mem s.regs.rbp (s.regs.rsp + 96#64) i h
  simpa only [BitVec.add_assoc] using congrArg UInt8.ofBitVec bytes

end Quic.HpMask.X86_64
