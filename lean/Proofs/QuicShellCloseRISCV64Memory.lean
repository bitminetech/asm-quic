import Expected.QuicShellCloseRISCV64
import Proofs.QuicShellCloseRISCV64Service
import Proofs.QuicShellCloseLoop
import Proofs.RISCV64Resident
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr.RISCV64 (read)
open Quic.HeapAlloc.Registered (offset_in)

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

variable {c : Layout} {s t u : RAMMachine} {p : Key} {l : Load .linuxRV}

theorem wordWrite (s : RAMMachine) (a v : Word) : word (patchWord s a v) a = v := by
  have each (i : Nat) (h : i < 8) :
      read (patchWord s a v) (plus a i) = (v >>> (8 * i)).setWidth 8 := by
    unfold Quic.ShellSockaddr.RISCV64.read plus
    rw [patchWord_byte s a v i h]
    rfl
  have first : read (patchWord s a v) a = (v >>> (8*0)).setWidth 8 := by
    simpa [plus] using each 0 (by decide)
  unfold word
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),
    each 3 (by decide),each 2 (by decide),each 1 (by decide),first]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals
    simp (disch := omega) only [decide_eq_true,Bool.true_and,Nat.reduceMul,Nat.reduceAdd]
    congr 1
    omega

theorem wordCongr {a : Word} (same : ∀ i < 8,
    t.mem[(plus a i).toNat]? = s.mem[(plus a i).toNat]?) : word t a = word s a := by
  have each (i : Nat) (h : i < 8) : read t (plus a i) = read s (plus a i) := by
    unfold Quic.ShellSockaddr.RISCV64.read; rw [same i h]
  have first : read t a = read s a := by simpa [plus] using each 0 (by decide)
  unfold word
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),each 3 (by decide),each 2 (by decide),each 1 (by decide),first]
  rfl

theorem inCell (e : Loaded c l p s) {off : Nat} (h : AlignedWord off) (i : Nat) (hi : i < 8) :
    (c.cell off).Contains (plus (c.physical off) i) :=
  offset_in (e.context off h).1
    (show Quic.HeapFree.Registered.inside (c.cell off) (c.physical off) 8 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) hi

theorem wordOutside (e : Loaded c l p s) (t : RAMMachine) (v : Word) {i j : Nat}
    (hi : AlignedWord i) (hj : AlignedWord j) (hne : i ≠ j) :
    word (patchWord t (c.physical j) v) (c.physical i) = word t (c.physical i) := by
  apply wordCongr
  intro d hd
  apply patchWord_outside
  intro k hk eq
  have same : plus (c.physical i) d = plus (c.physical j) k := BitVec.eq_of_toNat_eq eq
  exact e.separate i j hi hj hne _ (inCell e hi d hd) (same.symm ▸ inCell e hj k hk)

theorem wordsKeep (e : Loaded c l p s) (t : RAMMachine) (v : Word) {i j : Nat}
    (bound : i ≤ 4) (dest : j = 8 ∨ (j = 24 + 40 * i ∧ i < 4)) :
    (model c).Keeps p i t (patchWord t (c.physical j) v) := by
  have hj : AlignedWord j := by unfold AlignedWord; omega
  constructor
  · exact congrArg some (wordOutside e t v (i := 0) (by unfold AlignedWord;decide) hj (by omega))
  · intro k hk
    exact congrArg some (wordOutside e t v (i := 16 + 40 * k) (by unfold AlignedWord; omega)
      hj (by omega))
  · intro k hk
    exact congrArg some (wordOutside e t v (i := 24 + 40 * k) (by unfold AlignedWord; omega)
      hj (by omega))

theorem recordWrite (c : Layout) (p : Key) (t : RAMMachine) (i : Nat) (v : Word)
    (ok : Allowed .linux v) :
    (model c).Report p i ⟨v,0⟩ (patchWord t (c.physical (24 + 40 * i)) v) :=
  ⟨⟨ok,by intro h; cases h⟩,v,congrArg some (wordWrite _ _ _),fun _ => rfl⟩

theorem stableStart (c : Layout) (s : RAMMachine) : Stable c s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,.refl s⟩

theorem Stable.putReg (h : Stable c s t) (r : Register) (v : RegisterType r)
    (ok : r ∈ mutableRegs) : Stable c s (put t r v) := by
  refine ⟨?_,h.protectedBytes,h.resident⟩
  intro q away
  exact (read_put_other t r q v (fun eq => away (eq.symm ▸ ok))).trans (h.controls q away)

theorem Stable.write (h : Stable c s t) (a v : Word)
    (safe : ∀ i < 8, ¬ c.protectedRAM (plus a i).toNat) :
    Stable c s (patchWord t a v) := by
  have regs : (patchWord t a v).regs = t.regs := by
    clear h
    unfold patchWord
    generalize List.range 8 = bytes
    induction bytes generalizing t with
    | nil => rfl
    | cons i tail ih =>
      exact ih
  refine ⟨by rw [regs];exact h.controls,?_,h.resident.trans
    (RetainsRAM.patchList t a (List.range 8) (fun i => (v >>> (8 * i)).setWidth 8))⟩
  intro i protectedByte
  rw [patchWord_outside _ _ _ _ (fun j hj eq => safe j hj (eq ▸ protectedByte))]
  exact h.protectedBytes i protectedByte

end Quic.ShellClose.RISCV64
