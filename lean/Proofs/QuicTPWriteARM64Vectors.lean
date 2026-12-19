import Proofs.QuicTPWriteARM64ScalarPath

namespace Quic.TPWrite.ARM64.Frozen

open Arm64
open Quic.TPInt.Linked (Word)
open Quic.TPInt.ARM64
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

variable {base : Word} {s t : State}

def Inside (base pc : Word) : Prop := ∃ j : Fin words.length, pc = addr base j.val

theorem atSite {i : Nat} (h : i < 100) : Inside base (addr base i) := ⟨⟨i,h⟩,rfl⟩

private theorem appendClear {xs ys} : Within base (xs ++ ys) ↔ Within base xs ∧ Within base ys := by
  constructor
  · exact fun h => ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
  · exact fun ⟨a,b⟩ e m => (List.mem_append.mp m).elim (a e) (b e)

private theorem consClear : Within base (x :: xs) ↔ Inside base x.pc ∧ Within base xs := by simp [Within,Inside]
private theorem nilClear : Within base [] := by simp [Within,Inside]

private theorem copyClear (stage : Fin 3) (a b : Word) (n : Nat) :
    Within base (copyEvents base stage a b n) := by
  induction n generalizing a b with
  | zero => exact nilClear
  | succ n ih =>
    simp (disch := omega) only [copyEvents, appendClear, consClear, nilClear, copyHead, writerSetup,
      atSite, ih, true_and, and_true, ne_eq, not_false_eq_true]

private theorem publishClear (src dst : Word) (wide : Bool) (n : Nat) :
    Within base (publicationEvents base src dst wide n) := by
  rw [publicationEvents]
  by_cases step : publishWidth wide ≤ n
  · rw [if_pos step, appendClear]
    refine ⟨?_, publishClear _ _ _ _⟩
    cases wide <;> simp (disch := decide) only [if_true, Bool.false_eq_true, if_false, consClear, nilClear,
      publishSite, atSite, true_and, and_true, ne_eq, not_false_eq_true]
  · rw [if_neg step]
    cases wide
    · simp (disch := decide) only [Bool.false_eq_true, if_false, consClear, nilClear, publishSite,
        atSite, true_and, and_true, ne_eq, not_false_eq_true]
    · rw [if_pos rfl, appendClear]
      refine ⟨?_, publishClear _ _ _ _⟩
      simp (disch := decide) only [consClear, nilClear, publishSite, atSite, true_and,
        and_true, ne_eq, not_false_eq_true]
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega


def Propagates (base : Word) (s t : State) :=
  HasImage base s.mem → Kept s t

theorem Propagates.trans {u : State} (a : Propagates base s u) (b : Propagates base u t) :
    Propagates base s t := fun h => (a h).trans (b ((a h).image h))

private theorem stagePath {stage : Fin 3} (ran : StagedCall base stage s t w) :
    Propagates base s t := by
  obtain ⟨a,b,tr,pro,writer,copy,entry,_⟩ := ran
  refine Propagates.trans (wrapper pro ?_) (Propagates.trans
    (fun _ => Frozen.writer entry writer) (wrapper copy ?_))
  · simp (disch := omega) only [writerTrace, writerSetup, consClear, nilClear, atSite,
      true_and, and_true, ne_eq, not_false_eq_true]
  · refine appendClear.mpr ⟨?_,copyClear _ _ _ _⟩
    simp (disch := omega) only [copySetupTrace, writerSetup, consClear, nilClear, atSite,
      true_and, and_true, ne_eq, not_false_eq_true]

theorem preserves {s v u a b c d f g h t : State} {e : CallEntry base s}
    (run : CallExecution base s e v u a b c d f g h t wt ft) :
    Kept s t := by
  obtain ⟨pro,width,z,id,one,len,two,val,three,finish,pc,_,_,_,out,_,entry,_⟩ := run
  refine Propagates.trans (wrapper pro ?_) (Propagates.trans (fun _ => Frozen.width entry width)
    (Propagates.trans (wrapper z ?_) ((stagePath id).trans
    (Propagates.trans (wrapper one ?_) ((stagePath len).trans
    (Propagates.trans (wrapper two ?_) ((stagePath val).trans
    (Propagates.trans (wrapper three ?_) (wrapper finish ?_))))))))) e.image
  all_goals try solve
    | simp (disch := decide) only [prefixTrace, bridgeTrace, consClear, nilClear, atSite,
        true_and, and_true, ne_eq, not_false_eq_true]
  split at out <;> rw [out.1] <;>
    simp (disch := decide) only [capacityTrace, restoreTrace, publishSetupTrace, appendClear, consClear,
      nilClear, publishClear, atSite, true_and, and_true, ne_eq, not_false_eq_true]

end Quic.TPWrite.ARM64.Frozen
