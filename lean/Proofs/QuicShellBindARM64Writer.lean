import Proofs.QuicShellBindSupply
import Proofs.QuicShellBindARM64Attach

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Family nativeFamily nativeLength)
open Quic.StreamAdvance.ARM64 (perm_write8)

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

private theorem lazy_write8 (m : Memory) (a q : Word) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem nonLazy_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
      exact ⟨lazy_write8 m a q v h.1, ih _ h.2⟩

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at ⊢ h
  exact ⟨h.1, nonLazy_write8 _ _ _ _ _ h.2⟩


def writer : Writer Memory where
  get := fun m i => if i < 2^64 then some (m.read8 (BitVec.ofNat 64 i)) else none
  put := Memory.write8
  frame := fun m t => (∀ x, t.perm x = m.perm x) ∧
    ∀ x n, m.canRead x n = true → t.canRead x n = true
  refl := fun _ => ⟨fun _ => rfl,fun _ _ h => h⟩
  extend := fun _ t a b h => ⟨fun x => (perm_write8 _ _ _ _).trans (h.1 x),
    fun x n ok => readable_write8 t a x b n (h.2 _ _ ok)⟩
  hit := by intro m a b;simp [a.isLt,Memory.read8,Memory.write8]
  outside := by
    intro m a b i ne
    by_cases lt : i < 2^64
    · have diff : BitVec.ofNat 64 i ≠ a := fun eq => ne (by
        rw [← eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt])
      simp [Memory.read8,Memory.write8,diff,Ne.symm diff,lt]
    · simp [lt]

theorem familyBytes (os : OS) (m : Memory) (v : Address) (f : Family) (env : Replies)
    (src : ∀ i < 32, m.read8 (plus v i) = nativeByte os f env i) :
    familyWord os m v = BitVec.ofNat 64 (nativeFamily os f) := by
  have a : m.read8 v = nativeByte os f env 0 := by simpa [plus] using src 0 (by decide)
  have b : m.read8 (v+1#64) = nativeByte os f env 1 := src 1 (by decide)
  cases os <;> simp [familyWord,ShellAddress.familyOffset,Memory.readSized,Memory.read16,a,b,nativeByte]
  all_goals cases f <;> rfl

theorem sizeBytes (s : Memory) (v : Address) (f : Family)
    (src : ∀ i < 4, s.read8 (plus v i) = sizeByte f i) :
    intAt s v = BitVec.ofNat 64 (nativeLength f) := by
  have b0 : s.read8 v = sizeByte f 0 := by simpa [plus] using src 0 (by decide)
  have b1 : s.read8 (v+1#64) = sizeByte f 1 := src 1 (by decide)
  have b2 : s.read8 (v+2#64) = sizeByte f 2 := src 2 (by decide)
  have b3 : s.read8 (v+3#64) = sizeByte f 3 := src 3 (by decide)
  simp only [intAt,Memory.readSized,Memory.read32,BitVec.add_assoc,BitVec.reduceAdd,BitVec.add_zero,b0,b1,b2,b3]
  skip
  cases f <;> rfl

end Quic.ShellUDP.Bind.ARM64.BindProof
