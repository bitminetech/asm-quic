import Proofs.QuicDerSigGetARM64Steps

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntGet (address address_add region)
open Quic.DerIntGet.ARM64 (ByteFrame)

private theorem writeNoLazy (m : Memory) (base a : Address) (v : BitVec 8)
    (h : m.isLazyFree a = false) : (m.write8 base v).isLazyFree a = false := by
  unfold Memory.isLazyFree at *
  by_cases addr : a = base
  · subst a
    simp only [Memory.write8]
    cases m.rawPerm base <;> rfl
  · simpa only [Memory.write8, if_neg addr] using h

theorem readable {m t : Memory}
    (perm : ∀ a, t.perm a = m.perm a) (monotone : ∀ a, m.isLazyFree a = false → t.isLazyFree a = false) (base : Address) (width : Nat)
    (readable : m.canRead base width = true) : t.canRead base width = true := by
  have live (n : Nat) (addr : Address) (h : m.allNoLazyFree addr n = true) :
      t.allNoLazyFree addr n = true := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih =>
      rw [Memory.allNoLazyFree.eq_2] at h ⊢
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
      have before : m.isLazyFree addr = false := by
        cases hl : m.isLazyFree addr <;> simp_all
      exact Bool.and_eq_true_iff.mpr ⟨by simp [monotone addr before], ih _ rest⟩
  have permissions (n : Nat) (addr : Address) :
      t.allPerm (fun x => x.r) addr n = m.allPerm (fun x => x.r) addr n := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm.eq_2, perm, ih]
  unfold Memory.canRead at *
  obtain ⟨permission, noLazy⟩ := Bool.and_eq_true_iff.mp readable
  exact Bool.and_eq_true_iff.mpr
    ⟨by rwa [permissions], live width base noLazy⟩

theorem writeByteReadable (m : Memory) (base : Address) (v : BitVec 8) {a : Address} {w : Nat}
    (h : m.canRead a w = true) : (m.write8 base v).canRead a w = true :=
  readable (fun p => Quic.DerIntGet.ARM64.permWrite8 m base p v)
    (fun p => writeNoLazy m base p v) a w h

theorem writeWordReadable (m : Memory) (base : Address) (v : Address) {a : Address} {w : Nat}
    (h : m.canRead a w = true) : (m.write64 base v).canRead a w = true := by
  apply readable (fun p => Quic.DerIntGet.ARM64.permWrite m base p v) _ a w h
  intro p hp
  unfold Memory.write64
  repeat apply writeNoLazy
  exact hp

theorem stackWrite {p : Public} {offset : Nat} (valid : p.stackWritable.Valid)
    (fits : offset + 8 ≤ 80) (m : Memory) (v : Address) :
    ByteFrame p.stackWritable.Contains m (m.write64 (address (p.sp - 80) offset) v) := by
  apply ByteFrame.word
  intro j hj
  rw [address_add]
  exact Quic.DerIntGet.contains_of_index _ valid (by omega)

theorem frameWordOther (base : Address) (m : Memory) (v : Address) (i j : Nat)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (hi : i + 8 ≤ 80) (hj : j + 8 ≤ 80)
    (valid : (region base 80).Valid) :
    (m.write64 (address base i) v).read64 (address base j) = m.read64 (address base j) := by
  let permitted := fun a => ∃ off < 8, a = address (address base i) off
  have w : ByteFrame permitted m (m.write64 (address base i) v) :=
    ByteFrame.word (fun off ho => ⟨off, ho, rfl⟩)
  apply w.read64
  intro n hn ⟨off, hoff, eq⟩
  rw [address_add, address_add] at eq
  have a := Quic.DerIntGet.add_toNat base valid (by omega : j + n < 80)
  have b := Quic.DerIntGet.add_toNat base valid (by omega : i + off < 80)
  rw [eq] at a
  omega

theorem spAlignedOf (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have zero : s.sp &&& 15#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [State.spAligned, zero]

end Quic.DerSigGet.ARM64
