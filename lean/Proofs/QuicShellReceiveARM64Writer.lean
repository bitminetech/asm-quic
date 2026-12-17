import Proofs.QuicShellReceiveARM64Prepare
import Proofs.QuicShellReceiveImage

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (nativeFamily nativeLength)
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

theorem familyBytes (os : OS) (m : Memory) (v : Address) (d : Datagram)
    (src : ∀ i < 32, m.read8 (plus v i) = nativeByte os d i) :
    familyWord os m v = BitVec.ofNat 64 (nativeFamily os d.family) := by
  have a : m.read8 v = nativeByte os d 0 := by simpa [plus] using src 0 (by decide)
  have b : m.read8 (v+1#64) = nativeByte os d 1 := src 1 (by decide)
  cases os <;> simp [familyWord,ShellAddress.familyOffset,Memory.readSized,Memory.read16,a,b,nativeByte]
  all_goals cases d.family <;> rfl

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
