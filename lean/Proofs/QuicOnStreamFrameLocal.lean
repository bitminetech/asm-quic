import Proofs.QuicOnStreamFrameArithmetic

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten Spill submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {mem m : Bytes} {v w x : Address}

def argOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 0

def limitIndex (p : Profile) := p.stack * 2

def arg (b : Buffers) (p : Profile) (d : Nat) := b.args p + BitVec.ofNat 64 d

theorem argPos (b : Buffers) (p : Profile) (d : Nat) :
    arg b p d = b.fp p + BitVec.ofNat 64 (argOff p+d) := by
  rw [arg,BitVec.ofNat_add,← BitVec.add_assoc]
  cases p <;> rfl

theorem limitPos (b : Buffers) (p : Profile) :
    b.limitArgs p = arg b p (limitIndex p) := by cases p <;> rfl

structure Local (p : Profile) (b : Buffers) (v : Address) : Prop where
  cell : Cell p b v
  lo : (b.args p).toNat ≤ v.toNat
  hi : v.toNat + 8 ≤ (b.args p).toNat + 32

theorem argLocal (g : Geometry p b) {d : Nat} (ok : d+8 ≤ 32) (align : d % 8 = 0) :
    Local p b (arg b p d) ∧ (arg b p d).toNat = (b.args p).toNat + d := by
  have pos : (arg b p d).toNat = (b.args p).toNat + d :=
    offset_nat (subvalid g.stack (argsArea g).1) ok (by decide)
  refine ⟨⟨g.cell (argPos ..) ?_ ?_,by omega,by omega⟩,pos⟩
  all_goals cases p <;> simp only [argOff,frame] <;> omega

theorem limitLocals (g : Geometry p b) :
    Local p b (b.limitArgs p) ∧ Local p b (b.limitArgs p+8) ∧
    (b.limitArgs p+8).toNat = (b.limitArgs p).toNat + 8 := by
  have fit : limitIndex p + 16 ≤ 32 := by cases p <;> decide
  have align : limitIndex p % 8 = 0 := by cases p <;> decide
  have l := argLocal g (d := limitIndex p) (by omega) align
  have r := argLocal g (d := limitIndex p+8) (by omega) (by omega)
  rw [limitPos,show arg b p (limitIndex p)+8 = arg b p (limitIndex p+8) by
    rw [arg,arg,BitVec.ofNat_add,BitVec.add_assoc]; rfl]
  exact ⟨l.1,r.1,by rw [l.2,r.2,Nat.add_assoc]⟩

theorem apartWords {a c : Region} (dis : a.Disjoint c) (l : inside a v 8) (r : inside c x 8) :
    v.toNat + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ v.toNat := by
  by_cases h : x.toNat ≤ v.toNat
  · right
    apply Nat.le_of_not_lt
    intro hit
    exact dis v (submem l ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (8 : Nat); decide)⟩) (submem r ⟨h,hit⟩)
  · left
    apply Nat.le_of_not_lt
    intro hit
    exact dis x (submem l ⟨Nat.le_of_not_ge h,hit⟩)
      (submem r ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (8 : Nat); decide)⟩)

theorem stackKeeps (g : Geometry p b) (ok : inside (b.stack p) v 8) (mem : Bytes) (w : Address) :
    wordAt (written mem v w) (b.output+8) = wordAt mem (b.output+8) := by
  apply wordPreserved
  have h := apartWords (g.answerApart (by simp)) g.answerWords.2.1 ok
  omega

theorem Local.spill {base : Address} {saved : List Address}
    (l : Local p b v) (away : ∀ j < saved.length,
      let loc := base + BitVec.ofNat 64 (8*j)
      loc.toNat+8 ≤ (b.args p).toNat ∨ (b.args p).toNat+32 ≤ loc.toNat)
    (h : Spill base saved mem) (w : Address) :
    Spill base saved (written mem v w) := by
  intro j hj
  rw [wordPreserved,h j hj]
  have := away j hj
  have := l.lo
  have := l.hi
  omega

def stageWords (p : Profile) (r : Resources b m) (mem : Bytes) :=
  written (written mem (b.limitArgs p) (stop r)) (b.limitArgs p + 8) (BitVec.ofNat 64 r.size.fin)

theorem staged (g : Geometry p b) (r : Resources b m) (mem : Bytes) :
    Staged r p (stageWords p r mem) := by
  have eq := (limitLocals g).2.2
  change RxLimits.Request.mk (wordAt _ (b.limitArgs p + 0#64)) (wordAt _ (b.limitArgs p + 8)) = _
  rw [BitVec.add_zero,stageWords,wordPreserved _ _ _ _ (.inr (by omega)),wordWritten,wordWritten]
  rfl

end Quic.OnStreamFrame.Registered
