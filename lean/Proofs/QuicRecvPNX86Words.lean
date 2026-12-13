import Proofs.QuicRecvPNX86Entry
import Std.Tactic.BVDecide

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem wordOutside (m : Mem) (p q v : Word)
    (apart : ∀ i < 8, ∀ j < 8, addr q i ≠ addr p j) :
    (m.writeSize .q p v).readSize .q q = m.readSize .q q := by
  apply readN_eq q 8
  intro i hi
  exact writeNOutside m p _ v 8 (apart i hi)

theorem writeWordByte (m : Mem) (p v : Word) (k : Nat) (within : k < 8) :
    (m.writeSize .q p v).read (addr p k) = v.extractLsb' (8*k) 8 := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k
  all_goals
    simp only [addr, Mem.writeSize, Size.bytes, Mem.writeN, BitVec.add_assoc, BitVec.add_zero,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    simp (disch := bv_omega) only [Mem.read_write_same, Mem.read_write_ne]
    first | rfl | simp only [← BitVec.shiftRight_add, Nat.reduceAdd, BitVec.setWidth_ushiftRight_eq_extractLsb]

private theorem extractLow (v : Val) (b : BitVec 8) :
    ((v <<< 8) ||| b.setWidth 64).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega]

private theorem extractNext (v : Val) (b : BitVec 8) (k : Nat) (hk : k < 7) :
    ((v <<< 8) ||| b.setWidth 64).extractLsb' (8*(k+1)) 8 = v.extractLsb' (8*k) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have index : 8*(k+1)+i-8 = 8*k+i := by omega
  have outside : b.getLsbD (8*(k+1)+i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp [hi, show 8*(k+1)+i < 64 by omega, show ¬ (8*(k+1)+i < 8) by omega, index, outside]
  exact (BitVec.getLsbD_eq_getElem (by omega)).symm

private theorem extractReadN (m : Mem) (p : Val) (n k : Nat) (kn : k < n) (k8 : k < 8) :
    (m.readN p n).extractLsb' (8*k) 8 = m.read (addr p k) := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simpa only [Mem.readN, Nat.mul_zero, addr, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using extractLow (m.readN (p+1) n) (m.read p)
    | succ k =>
      rw [Mem.readN, extractNext _ _ _ (by omega), ih _ _ (by omega) (by omega)]
      congr 1
      unfold addr
      rw [BitVec.ofNat_add]
      bv_omega

theorem readWordByte (m : Mem) (p : Val) (k : Nat) (lt : k < 8) :
    (m.readSize .q p).extractLsb' (8*k) 8 = m.read (addr p k) :=
  extractReadN m p 8 k lt lt

theorem wordOn (m : Mem) (p v : Word) : (m.writeSize .q p v).readSize .q p = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k := Nat.div_lt_of_lt_mul (show i < 8*8 by exact hi)
  have get := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    ((readWordByte (m.writeSize .q p v) p (i/8) k).trans (writeWordByte m p v (i/8) k))
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega] at get
  rwa [show 8 * (i/8) + i%8 = i by omega] at get

theorem frameWordsApart {os : OS} {l : Load os.profile} {g : Guest}
    (loaded : Loaded os l g) {a b : Nat} (af : a + 8 ≤ 96) (bf : b + 8 ≤ 96)
    (apart : a + 8 ≤ b ∨ b + 8 ≤ a) :
    ∀ i < 8, ∀ j < 8, addr (addr (frame g.machine) a) i ≠ addr (addr (frame g.machine) b) j := by
  intro i hi j hj eq
  rw [address_add, address_add] at eq
  have valid : (frame g.machine).toNat + 96 ≤ 2^64 := frameValid loaded
  have n := congrArg BitVec.toNat eq
  rw [addrValue _ _ (by omega), addrValue _ _ (by omega)] at n
  omega

theorem spillRead {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {n j : Nat} (bound : n ≤ 6) (read : j < n) :
    (spillMemory g.machine n).readSize .q (spill g.machine (j+1)) = g.machine.regs.get (savedReg j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((spillMemory g.machine n).writeSize .q (spill g.machine (n+1)) _).readSize .q
      (spill g.machine (j+1)) = _
    by_cases same : j = n
    · subst j
      exact wordOn _ _ _
    · have first := spillLocation g.machine (n := j+1) (by omega)
      have last := spillLocation g.machine (n := n+1) (by omega)
      rw [first, last, wordOutside _ _ _ _ (frameWordsApart loaded (by omega) (by omega) (by omega))]
      rw [← first]
      exact ih (by omega) (by omega)

def SavedWords (g : Guest) (memory : Mem) : Prop :=
  memory.readSize .q (addr (frame g.machine) 40) = g.layout.seen.base ∧
  ∀ j < 6, memory.readSize .q (spill g.machine (j+1)) = g.machine.regs.get (savedReg j)

theorem savedAfterStore {os : OS} {l : Load os.profile} {g : Guest}
    (loaded : Loaded os l g) {m : Mem} (saved : SavedWords g m) {off : Nat} (bound : off + 8 ≤ 40)
    (v : Word) : SavedWords g (m.writeSize .q (addr (frame g.machine) off) v) := by
  refine ⟨?_, ?_⟩
  · rw [wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by omega) (by omega))]
    exact saved.1
  · intro j hj
    have location := spillLocation g.machine (n := j+1) (by omega)
    rw [location, wordOutside _ _ _ _ (frameWordsApart loaded (by omega) (by omega) (by omega)), ← location]
    exact saved.2 j hj

theorem savedAtEntry {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    SavedWords g (localPointers g) := by
  unfold localPointers
  simp only [address_add]
  apply savedAfterStore loaded (off := 8) _ (by decide)
  refine ⟨wordOn _ _ _, ?_⟩
  intro j hj
  have location := spillLocation g.machine (n := j+1) (by omega)
  rw [location, wordOutside _ _ _ _ (frameWordsApart loaded (by omega) (by decide) (by omega)), ← location]
  exact spillRead loaded (by decide) hj

end Quic.RecvPN.X86_64
