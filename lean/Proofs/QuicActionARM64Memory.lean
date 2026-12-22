import Proofs.QuicActionARM64Replay
import Proofs.QuicActionMemory

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

private theorem perm8 (m : Memory) (p : Address) (v : BitVec 8) (q : Address) :
    (m.write8 p v).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, h]
    | some val =>
      obtain ⟨perm, byte⟩ := val
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.write8, Memory.perm, h]

theorem perm64 (m : Memory) (p v q : Address) :
    (m.write64 p v).perm q = m.perm q := by
  simp [Memory.write64, perm8]

theorem allPerm64 (m : Memory) (p v q : Address) (test : Option Perm → Bool) (n : Nat) :
    (m.write64 p v).allPerm test q n = m.allPerm test q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm64, ih]

@[simp] theorem canWrite64 (m : Memory) (p v q : Address) (n : Nat) :
    (m.write64 p v).canWrite q n = m.canWrite q n := allPerm64 m p v q _ n

@[simp] theorem canExec64 (m : Memory) (p v q : Address) (n : Nat) :
    (m.write64 p v).canExec q n = m.canExec q n := allPerm64 m p v q _ n

theorem cellsOther (m : Memory) (p v q : Address)
    (apart : ∀ j < 8, q ≠ address p j) :
    (m.write64 p v).cells q = m.cells q := by
  have h0 : q ≠ p := by simpa [address] using apart 0 (by decide)
  have h1 : q ≠ p + 1#64 := apart 1 (by decide)
  have h2 : q ≠ p + 2#64 := apart 2 (by decide)
  have h3 : q ≠ p + 3#64 := apart 3 (by decide)
  have h4 : q ≠ p + 4#64 := apart 4 (by decide)
  have h5 : q ≠ p + 5#64 := apart 5 (by decide)
  have h6 : q ≠ p + 6#64 := apart 6 (by decide)
  have h7 : q ≠ p + 7#64 := apart 7 (by decide)
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem read8Other (m : Memory) (p v q : Address)
    (apart : ∀ j < 8, q ≠ address p j) :
    (m.write64 p v).read8 q = m.read8 q := by
  simp only [Memory.read8,cellsOther m p v q apart]

theorem read8Same (m : Memory) (p v : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p v).read8 (address p i) = byte v.toNat i := by
  change (m.write64 p v).read8 (address p i) = BitVec.ofNat 8 (v.toNat >>> (8 * i))
  have eq : BitVec.ofNat 8 (v.toNat >>> (8 * i)) = (v >>> (8*i)).setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight]
  rw [eq, BitVec.setWidth_ushiftRight_eq_extractLsb]
  have cs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [address, Memory.read8, Memory.write64, Memory.write8] <;> bv_omega

theorem byteWrite64 (m : Memory) (p v : Address) (valid : (Region.mk p 8).Valid) :
    (m.write64 p v).read8 = writeWord m.read8 p v := by
  funext q
  by_cases inside : (Region.mk p 8).Contains q
  · obtain ⟨i, hi, rfl⟩ := inBounds valid inside
    exact (read8Same m p v i hi).trans (insideOverwrite valid hi).symm
  · rw [writeWord, outsideOverwrite inside]
    exact read8Other m p v q (fun j hj eq => inside (eq.symm ▸ addressIn valid hj))

theorem preserveImage64 {base p : Address} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i < 8, ∀ j < imageArm.length, address p i ≠ address base j)
    (v : Address) : HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨al, ex, bytes⟩ := loaded i
  have inside (j : Nat) (hj : j < 4) : 4 * i.val + j < imageArm.length := by
    have h : i.val < 25 := i.isLt
    change 4 * i.val + j < 100
    omega
  have same (j : Nat) (hj : j < 4) :
      (m.write64 p v).read8 (address (site base i.val) j) =
        m.read8 (address (site base i.val) j) := by
    apply read8Other
    intro k hk
    rw [site, address_assoc]
    exact (apart k hk (4 * i.val + j) (inside j hj)).symm
  change _ ∧ (m.write64 p v).canExec (site base i.val) 4 = true ∧ _
  refine ⟨al, (canExec64 _ _ _ _ _).trans ex, ?_⟩
  simp only [Memory.read32, BitVec.add_zero]
  have eq0 : (m.write64 p v).read8 (site base i.val) = m.read8 (site base i.val) :=
    by simpa only [address0] using same 0 (by decide)
  have eq1 : (m.write64 p v).read8 (site base i.val + 1#64) = m.read8 (site base i.val + 1#64) := same 1 (by decide)
  have eq2 : (m.write64 p v).read8 (site base i.val + 2#64) = m.read8 (site base i.val + 2#64) := same 2 (by decide)
  have eq3 : (m.write64 p v).read8 (site base i.val + 3#64) = m.read8 (site base i.val + 3#64) := same 3 (by decide)
  rw [eq0, eq1, eq2, eq3]
  simpa only [Memory.read32, BitVec.add_zero] using bytes

end Quic.Action.ARM64
