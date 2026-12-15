import Proofs.QuicV2ARM64Path
import Proofs.QuicV2Decode

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {b r : Word}
private theorem avoid {n : Nat} (away : n ≤ (r-b).toNat) {off : Word} (small : off.toNat < n) :
    b + off ≠ r := by
  intro eq
  subst r
  rw [BitVec.add_comm b,BitVec.add_sub_cancel] at away
  omega

def Guard (r : Word) (es : List TraceEvent) (n : Nat) := Clear r es ∧ es.length ≤ n

private theorem Guard.join {x y : List TraceEvent} {m n k : Nat}
    (a : Guard r x m) (c : Guard r y n) (h : m+n ≤ k) : Guard r (x ++ y) k := by
  refine ⟨?_,by rw [List.length_append];exact Nat.le_trans (Nat.add_le_add a.2 c.2) h⟩
  intro e he
  rcases List.mem_append.mp he with t|t
  · exact a.1 e t
  · exact c.1 e t

private theorem leafGuard (away : 88 ≤ (r-b).toNat) (i c o n : Word) (w : Nat) (h : w ≤ 8) :
    Guard r (leafTrace b i c o n w) 58 := by
  have split : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
  constructor
  · by_cases z : n = 0#64 <;> by_cases f : w ≤ n.toNat <;>
      simp [Clear,leafTrace,Quic.Vget.path,z,f,List.forall_mem_append,
        List.forall_mem_flatMap,List.forall_mem_map,relativeAddress] <;>
      repeat' first | (apply And.intro) | exact avoid away (by decide) |
        (intro eq; subst r; simp at away; done)
    intro x y z mem
    rcases mem with ⟨_,_,a|a|a|a|a|a⟩|a|a|a|a|a <;> rw [a.1] <;> exact avoid away (by decide)
  · by_cases z : n = 0#64 <;> by_cases f : w ≤ n.toNat <;>
      simp [leafTrace,Quic.Vget.path,z,f] <;>
      rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [List.range_succ]

private theorem copyGuard (away : 228 ≤ (r-b).toNat) (i o : Word) (start len : Nat) :
    Guard r (copyEvents b i o start len) (5*len) := by
  induction len generalizing start with
  | zero => exact ⟨by simp [Clear,copyEvents],by simp [copyEvents]⟩
  | succ n ih =>
    rw [copyEvents]
    refine Guard.join (m := 5) ?_ (ih (start+1)) (by omega)
    refine ⟨?_,Nat.le_refl _⟩
    simp [Clear]
    repeat' first | constructor | exact avoid away (by decide)

private theorem savesTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (savesTrace b fp) 7 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,savesTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem setupTraceGuard (away : 228 ≤ (r-b).toNat) (c : Word) :
    Guard r (setupTrace b c) 6 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,setupTrace,firstCallSites]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem testTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (testTrace b fp) 6 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,testTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem spillsTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (spillsTrace b fp) 8 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,spillsTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem secondCallTraceGuard (away : 228 ≤ (r-b).toNat) :
    Guard r (secondCallTrace b) 4 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,secondCallTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem storesTraceGuard (away : 228 ≤ (r-b).toNat) (fp out : Word) :
    Guard r (storesTrace b fp out) 11 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,storesTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem epilogueTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (epilogueTrace b fp) 7 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,epilogueTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem emptyTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (emptyTrace b fp) 11 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,emptyTrace,epilogueTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem rejectTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (rejectTrace b fp) 8 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,rejectTrace,epilogueTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)

private theorem secondRejectTraceGuard (away : 228 ≤ (r-b).toNat) (fp : Word) :
    Guard r (secondRejectTrace b fp) 12 := by
  refine ⟨?_,Nat.le_refl _⟩
  simp [Clear,secondRejectTrace,epilogueTrace]
  repeat' first | constructor | exact avoid away (by decide) | (intro eq; subst r; simp at away)


theorem guarded (k : Public) (h : Away k.base k.resume) (l : k.leaf = k.base - 57008)
    (fst : k.first ≤ 8) (snd : k.second ≤ 8) : Guard k.resume (plan k) 240 := by
  have ab := h.1
  have al : 88 ≤ (k.resume - k.leaf).toNat := by rw [l];exact h.2
  have init : Guard k.resume (initialPlan k) 71 :=
    ((savesTraceGuard ab _).join (setupTraceGuard ab _) (k := 13) (by decide)).join
      (leafGuard al _ _ _ _ _ fst) (by decide)
  have clip : clipped k ≤ 8 := Nat.min_le_left ..
  have copy := copyGuard ab (cursor k) (sp k + 96) 0 (clipped k)
  have pre : Guard k.resume (preparePlan k) 110 :=
    (((spillsTraceGuard ab _).join copy (k := 48) (by omega)).join
      (secondCallTraceGuard ab) (k := 52) (by decide)).join (leafGuard al _ _ _ _ _ snd) (by decide)
  have last : Guard k.resume (finalPlan k) 18 := by
    unfold finalPlan
    split
    · exact (storesTraceGuard ab _ _).join (epilogueTraceGuard ab _) (by decide)
    · have g := secondRejectTraceGuard ab (sp k)
      exact ⟨g.1,Nat.le_trans g.2 (by decide)⟩
  unfold plan restPlan
  split
  · split
    · exact init.join ((testTraceGuard ab _).join (pre.join last (k := 128) (by decide))
        (k := 134) (by decide)) (by decide)
    · exact init.join ((testTraceGuard ab _).join (emptyTraceGuard ab _) (k := 17) (by decide))
        (by decide)
  · exact init.join (rejectTraceGuard ab _) (by decide)

theorem Call.guard {os : OS} (a : Call os) : Guard (Linked.resume a.l) (plan a.key) 240 := by
  apply guarded a.key a.away a.leaf
  · change width _ _ _ ≤ 8
    unfold Quic.Vget.width
    split
    · decide
    · exact (Quic.Vget.width_bounds _).2
  · simp only [Call.key,originalKey,Registered.publicKey]
    split
    · exact (Quic.Vget.width_bounds _).2
    · decide

end Quic.V2.ARM64
