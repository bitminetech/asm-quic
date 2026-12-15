import Expected.QuicV2X86_64Plan
import Proofs.QuicV2Decode

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.SetLossTimer.RFC9002 (Prefix)
open Quic.Vget.X86_64 (Fetched expectedTrace)
abbrev Until (b r : Val) := Prefix (advance b) (fun u => u.rip = r)
def InLeaf (b : Val) (es : List TraceEvent) := ∀ e ∈ es, (e.1-b).toNat < 77

theorem expectedSites (b : Val) (s : Cpu) : InLeaf b (expectedTrace b s) := by
  have short (i : Val) (h : i.toNat < 77) : (b+i-b).toNat < 77 := by
    rw [BitVec.add_comm,BitVec.add_sub_cancel];exact h
  by_cases z : Quic.Vget.X86_64.available s = 0 <;>
    by_cases f : Quic.Vget.X86_64.selectedWidth s ≤ (Quic.Vget.X86_64.available s).toNat <;>
    simp only [InLeaf,expectedTrace,Quic.Vget.path,z,f,eq_self,↓reduceIte,List.forall_mem_append,
      List.forall_mem_flatMap,List.forall_mem_map,List.forall_mem_cons,relativeAddress,List.forall_mem_nil] <;>
    repeat' first | apply And.intro | exact short _ (by decide) | exact True.intro | (intro x) | contradiction

variable {s t : Cpu} {b r : Val} {es : List TraceEvent}

private theorem leafUntil (h : Fetched (b-57968) s es t) (away : Away b r)
    (inside : InLeaf (b-57968) es) : Until b r s t := by
  induction h with
  | done => exact .done _
  | @next s t i trace live fetch _ ih =>
    have small : (s.rip-(b-57968)).toNat < 77 := inside _ List.mem_cons_self
    have disjoint : ¬ (s.rip-b).toNat < 219 := by bv_omega
    have no : s.rip ≠ r := fun eq => Nat.not_lt.mpr away.2 (eq ▸ small)
    refine .next no ?_ (ih (fun _ h => inside _ (List.mem_cons_of_mem _ h)))
    unfold advance
    rw [if_neg disjoint,fetch]
    rfl

theorem Route.untilReturn {ls} (h : Route b s es ls t) (away : Away b r) : Until b r s t := by
  induction h with
  | @single s i live fetch inside =>
    have no : s.rip ≠ r := fun eq => Nat.not_lt.mpr away.1 (eq ▸ inside)
    refine .next no ?_ (.done _)
    unfold advance
    rw [if_pos inside,fetch]
    rfl
  | done => exact .done _
  | invoke _ h _ => exact leafUntil h away (expectedSites _ _)
  | append _ _ ih jh => exact ih.trans jh

theorem leafBound (k : Public) (p c n : Val) (w : Nat) (h : w ≤ 8) :
    (leafTrace k p c n w).length ≤ 67 := by
  have choices : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
  by_cases z : n = 0#64 <;> by_cases f : w ≤ n.toNat <;>
    simp [leafTrace,Quic.Vget.path,z,f] <;>
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [List.range_succ]

theorem copyLength (k : Public) (i n : Nat) : (copyEvents k i n).length = 5*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyEvents,List.length_append,ih]
    change 5+5*n = _
    omega

theorem bound (k : Public) (fst : k.first ≤ 8) (snd : k.second ≤ 8) : (plan k).length ≤ 272 := by
  have first := leafBound k k.wire k.count k.extent _ fst
  have second := leafBound k (fp k+40) (fp k+48) (count k) _ snd
  have clip : clipped k ≤ 8 := Nat.min_le_left ..
  unfold plan restPlan
  repeat' first | split
  all_goals simp only [firstPlan,secondPlan,List.length_append,copyLength,events,List.length_map,
    beginRows,testRows,dispatchRows,setupRows,callRows,checkRows,goodRows,badRows,endRows,
    List.length_cons,List.length_nil] <;> omega

end Quic.V2.X86_64
