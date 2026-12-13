import Proofs.QuicCrxCompactX86Copy
import Proofs.QuicCrxCompactSlotView

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem readByteWritten (m : Mem) (p : Word) (v : BitVec 8) : (m.write p v).read p = v := by
  simp [Mem.write, Mem.read]

theorem readByteOther (m : Mem) (p q : Word) (v : BitVec 8) (apart : q ≠ p) :
    (m.write p v).read q = m.read q := by
  simp [Mem.write, Mem.read, Ne.symm apart]

theorem readWordLayout (m : Mem) (p : Word) :
    word m.read p = m.readSize .q p := by
  unfold word
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [offset, Mem.readSize, Size.bytes, Mem.readN, List.foldl_cons, List.foldl_nil,
    Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    (repeat first | rw [BitVec.getLsbD_append] |
      simp (config := {decide := true}) only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge, Nat.reduceMul,
        Nat.reduceSub, Bool.true_and, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.false_or, Bool.or_false, decide_true, decide_false]) <;> rfl

private theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      bv_omega
    rw [equality]
    exact apart (i+1) (by omega)

private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [writeN_other _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

theorem writeWordView (m : Mem) (p v : Word) :
    (m.writeSize .q p v).read = encodeWord m.read p v := by
  funext addr
  unfold encodeWord
  dsimp only
  split
  · rename_i hi
    let i := (addr-p).toNat
    have off : addr = offset p i := by
      change addr = p + BitVec.ofNat 64 (addr-p).toNat
      rw [BitVec.ofNat_toNat]
      bv_omega
    calc
      _ = (m.writeSize .q p v).read (offset p i) := congrArg _ off
      _ = (v >>> (8*i)).truncate 8 := by
        have within : i < 8 := hi
        change (m.writeN p v 8).read (p + BitVec.ofNat 64 i) = _
        rw [roundtrip_writeN_in _ _ _ _ _ within (by decide)]
  · rename_i hi
    apply writeN_other
    intro i bound same
    change i < 8 at bound
    have eq : (addr-p).toNat = i := by
      rw [same]
      have e : (p + BitVec.ofNat 64 i) - p = BitVec.ofNat 64 i := by bv_omega
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      omega
    exact hi (eq ▸ bound)

theorem preserveWordImage {base p : Word} {s : State} (img : Image base s)
    (apart : ∀ i (j : Fin x86Bytes.length), i < 8 → offset p i ≠ offset base j) (v : Word) :
    Image base {s with cpu := {s.cpu with mem := s.cpu.mem.writeSize .q p v}} := by
  intro j
  have old := img j
  refine ⟨?_, old.2⟩
  change (s.cpu.mem.writeSize .q p v).read (offset base j) = _
  rw [writeWordView, encodeWordUnchanged _ _ _ _ (fun i hi => (apart i j hi).symm)]
  exact old.1

theorem readWordUnchanged (m : Mem) (p q v : Word)
    (apart : ∀ i j, i < 8 → j < 8 → offset q i ≠ offset p j) :
    (m.writeSize .q p v).readSize .q q = m.readSize .q q := by
  rw [← readWordLayout, ← readWordLayout, writeWordView]
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil,
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 0 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 1 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 2 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 3 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 4 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 5 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 6 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 7 j (by decide) hj)]

end Quic.CrxCompact.X86_64
