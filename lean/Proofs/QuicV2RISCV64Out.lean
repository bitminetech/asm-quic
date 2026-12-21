import Expected.QuicV2RISCV64Baseline
import Proofs.QuicV2RISCV64Stage
import Proofs.QuicV2RISCV64FinalOps

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}


theorem Grants.outNat (h : Grants g) {i : Nat} (hi : i < 24) :
    (outAt g i).toNat = g.out.toNat + i :=
  offNat _ _ (by have := h.outBound; omega)

theorem Grants.outNe (h : Grants g) {i j : Nat} (hi : i < 24) (hj : j < 24) (ne : i ≠ j) :
    (g.phys (outAt g i)).toNat ≠ (g.phys (outAt g j)).toNat := by
  intro e
  have eq := h.unique _ _ (.inr ⟨i,hi,rfl⟩) (.inr ⟨j,hj,rfl⟩) (BitVec.eq_of_toNat_eq e)
  have := congrArg BitVec.toNat eq
  rw [h.outNat hi,h.outNat hj] at this
  omega

def publish (g : Guest) (m : RAMMachine) (i : Nat) (v : Address) :=
  patchWord m (g.phys (outAt g (8 * i))) v

theorem Grants.outLinear (h : Grants g) {i j : Nat} (hi : i < 3) (hj : j < 8) :
    g.phys (outAt g (8 * i+j)) = g.phys (outAt g (8 * i)) + BitVec.ofNat 64 j := by
  unfold outAt
  rw [← along]
  exact h.linear _ (.inr ⟨i,hi,rfl⟩) j hj

theorem publishAt (h : Grants g) {i : Nat} (hi : i < 3) (v : Address) :
    g.word (publish g m i v) (outAt g (8 * i)) = v := by
  apply mappedWord
  intro j hj
  change g.read _ (relativeAddress (relativeAddress g.out (8 * i)) j) = _
  rw [along]
  unfold Guest.read publish
  rw [show g.phys (relativeAddress g.out (8 * i+j)) = _ from h.outLinear hi hj]
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (patchWord_byte m _ v j hj)

theorem publishOther (h : Grants g) {i j : Nat} (hi : i < 3) (hj : j < 3) (ne : i ≠ j) (v : Address) :
    g.word (publish g m i v) (outAt g (8*j)) = g.word m (outAt g (8*j)) := by
  apply wordSame
  intro k hk
  unfold outAt
  rw [along]
  unfold Guest.read publish
  rw [patchWord_outside]
  intro n hn
  rw [← h.outLinear hi hn]
  exact h.outNe (i := 8*j+k) (by omega) (by omega) (by omega)

structure ExitFrame (g : Guest) (m : RAMMachine) : Prop extends Frame g m where
  sp : m.regs.get? .x2 = some g.fp
  kept : Kept g m
  present : RetainsRegs g.s m

theorem Safe.exit (f : Safe g m) : ExitFrame g m := ⟨f.toFrame,f.sp,f.kept,f.present⟩

theorem ExitFrame.set (f : ExitFrame g m) (r : Register) (v : RegisterType r) (ok : changed r)
    (ne : r ≠ .x2) : ExitFrame g (put m r v) := by
  refine ⟨f.toFrame.set _ _ ok,?_,f.kept,f.present.set _ _⟩
  rw [read_put_other _ _ _ _ (Ne.symm ne),f.sp]

def emit (g : Guest) (m : RAMMachine) (fall i : Nat) (v : Address) :=
  put (publish g (phase g m fall) i v) .PC (spot g fall)

theorem ExitFrame.emitAt (f : ExitFrame g m) (h : Grants g) (fall i : Nat) (hi : i < 3) (v : Address) :
    ExitFrame g (emit g m fall i v) := by
  have a : ExitFrame g (phase g m fall) := f.set _ _ (by decide) (by decide)
  suffices b : ExitFrame g (publish g (phase g m fall) i v) from b.set _ _ (by decide) (by decide)
  refine ⟨⟨?_,?_,a.retains.trans (.patchWordRAM _ (g.phys (outAt g (8 * i))) v)⟩,?_,?_,a.present.wordStore _ _⟩
  · intro r hr
    unfold publish
    rw [wordRegs,a.regs _ hr]
  · intro j hj
    unfold publish
    rw [patchWord_outside,a.ram _ hj]
    intro k hk
    rw [← h.outLinear hi hk]
    exact hj.2 _ (by omega)
  · unfold publish
    rw [wordRegs,a.sp]
  · intro j hj
    rw [← a.kept j hj]
    apply wordSame
    intro k hk
    unfold slot
    rw [along]
    unfold Guest.read publish
    rw [patchWord_outside]
    intro n hn
    rw [← h.outLinear hi hn]
    exact h.disjoint (i := 8*j+k) (by omega) (by omega)

structure Exit (g : Guest) (m : RAMMachine) : Prop extends ExitFrame g m where
  pc : At g m 156
  resultOK : (result g.input = .error 2 ∧ m.regs.get? .x10 = some 2 ∧ Unchanged g m) ∨
    ∃ v, result g.input = .ok v ∧ m.regs.get? .x10 = some 0 ∧ Published g m v

theorem reject (h : Grants g) (f : Safe g m) (pc : At g m 156)
    (status : m.regs.get? .x10 = some 2) (bad : result g.input = .error 2) : Exit g m := by
  refine ⟨f.exit,pc,.inl ⟨bad,status,f.untouched,?_⟩⟩
  intro i hi
  unfold Guest.read
  rw [f.untouched]
  exact ⟨fun j hj => Ne.symm (h.disjoint hj hi),by intro j hj; omega⟩

theorem badRoute (h : Grants g) (f : Safe g m) (pc : At g m 128) (bad : result g.input = .error 2) :
    ∃ t, Chain g m (badRows g.key) t ∧ Exit g t := by
  have a := run128 h f.toFrame pc
  have fa := f.assignAt 130 .x10 0 (by decide) (by decide)
  have b := run130 h fa.toFrame (read_put _ _ _)
  have fb := fa.assignAt 132 .x11 0 (by decide) (by decide)
  have c := run132Taken (x := 0) h fb.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [assign,phase,read_put_other,read_put]) rfl
  have fc := fb.hopTo 134 154
  have d := run154 h fc.toFrame (read_put _ _ _)
  have fd := fc.assignAt 156 .x10 2 (by decide) (by decide)
  exact ⟨_,a.append (b.append (c.append d)),reject h fd (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) bad⟩

end Quic.V2.RISCV64
