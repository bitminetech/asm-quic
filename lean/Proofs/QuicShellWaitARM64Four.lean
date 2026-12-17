import Proofs.QuicShellWaitARM64Load



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem writeFour {A : Address → Prop} (m : Memory) (a : Address) (x : BitVec 32)
    (grant : ∀ i < 4, A (a + BitVec.ofNat 64 i)) : MemoryFrame A m (m.write32 a x) := by
  refine ⟨?_,fun q => Quic.StreamAdvance.ARM64.perm_write32 m a q x,
    fun q w => Quic.HeapAlloc.ARM64.readable_write32 m a q x w⟩
  intro q no
  have out (i : Nat) (h : i < 4) : q ≠ a + BitVec.ofNat 64 i :=
    fun eq => no (eq ▸ grant i h)
  have other (m : Memory) (a : Address) (v : BitVec 8) (ne : q ≠ a) :
      (m.write8 a v).read8 q = m.read8 q := by simp [Memory.read8,Memory.write8,ne]
  unfold Memory.write32
  rw [other _ _ _ (out 3 (by decide)),other _ _ _ (out 2 (by decide)),
    other _ _ _ (out 1 (by decide)),other _ _ _ (out 0 (by decide))]

theorem readFour (m : Memory) (p : Word) (v : BitVec 32) :
    (m.write32 p v).read32 p = v := by
  simp only [Memory.read32,Memory.write32,Memory.read8,Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']

theorem offsetAway {a : Word} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    plus a i ≠ plus a j := by
  intro eq
  have same := congrArg (fun x : Word => (x-a).toNat) eq
  simp only [plus,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at same
  exact ne same

end Quic.ShellTime.ARM64.WaitProof
