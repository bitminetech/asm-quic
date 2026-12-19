import Proofs.QuicFrameStreamBudget
import Proofs.QuicFrameStreamRISCV64Scope

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

theorem repeatSafe (e : Loaded load a) (i n : Nat) (room : i+n < a.b.capacity) :
    Scoped .linuxRV a.b (repeatLog a.b i n) ∧ (repeatLog a.b i n).length ≤ 7*n := by
  induction n with
  | zero => exact ⟨Scoped.empty,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨ok,sz⟩ := ih (by omega)
    refine ⟨((ok.append (moreTestLogScope e)).append (tailReadLogScope e room)).append (appendLogScope e),?_⟩
    simp only [repeatLog,List.length_append,moreTestLog,tailReadLog,appendLog,List.length_cons,List.length_nil]
    omega

theorem fieldSafe (e : Loaded load a) (stop i w : Nat) (present : Bool)
    (extent : stop ≤ a.b.capacity) (limit : w ≤ 8) :
    Scoped .linuxRV a.b (fieldLog a.b stop i w present) ∧
    (fieldLog a.b stop i w present).length ≤ 72 := by
  unfold fieldLog
  have gate := gateLogScope e
  by_cases yes : present = true
  · rw [if_pos yes]
    by_cases short : stop ≤ i
    · rw [if_pos short]
      exact ⟨gate.append ((nonemptyLogScope e).append Scoped.empty),by simp [gateLog,nonemptyLog]⟩
    rw [if_neg short]
    have read : Scoped .linuxRV a.b (inspectLog a.b i) :=
      ((leadReadLogScope e (by omega)).append (widthLogScope e)).append (roomLogScope e)
    by_cases miss : stop < i + w
    · rw [if_pos miss]
      refine ⟨gate.append ((nonemptyLogScope e).append (read.append Scoped.empty)),?_⟩
      simp [gateLog,nonemptyLog,inspectLog,leadReadLog,widthLog,roomLog]
    rw [if_neg miss]
    obtain ⟨safe,sz⟩ := repeatSafe e i (w-1) (by omega)
    have done : Scoped .linuxRV a.b (completeLog a.b i w) :=
      ((leadLogScope e).append safe).append (moreTestLogScope e)
    refine ⟨gate.append ((nonemptyLogScope e).append (read.append done)),?_⟩
    simp only [gateLog,nonemptyLog,inspectLog,leadReadLog,widthLog,roomLog,completeLog,leadLog,
      moreTestLog,List.length_append,List.length_cons,List.length_nil]
    omega
  · rw [if_neg yes]
    exact ⟨gate.append Scoped.empty,by simp [gateLog]⟩

theorem roundSafe (e : Loaded load a) (stop n : Nat) (present : Bool)
    (rest : Nat → List Nat → List Event) (i : Nat) (ts : List Nat)
    (extent : stop ≤ a.b.capacity) (tags : Small ts) (index : n ≤ 3)
    (budget : Nat) (after : ∀ j us, Small us →
      Scoped .linuxRV a.b (rest j us) ∧ (rest j us).length ≤ budget) :
    Scoped .linuxRV a.b (roundLog a.b stop n present rest i ts) ∧
      (roundLog a.b stop n present rest i ts).length ≤ 77 + budget := by
  obtain ⟨field,sz⟩ := fieldSafe e stop i _ present extent tags.head
  unfold roundLog
  split
  · refine ⟨field.append Scoped.empty,?_⟩
    rw [List.append_nil]; omega
  · obtain ⟨safe,num⟩ := after (nextPos present ts i) _ (tags.next present)
    refine ⟨field.append (((saveLogScope e index).append (advanceLogScope e)).append safe),?_⟩
    simp only [List.length_append,saveLog,advanceLog,List.length_cons,List.length_nil]
    omega

theorem adjustSafe (e : Loaded load a) (q : Request) (r : Option Header) :
    Scoped .linuxRV a.b (adjustLog a.b q r) ∧ (adjustLog a.b q r).length ≤ 8 := by
  unfold adjustLog
  split
  · unfold choiceLog
    split
    · exact ⟨(measureLogScope e).append ((choicePrefixScope e).append Scoped.empty),
        by simp [measureLog,choicePrefix]⟩
    · exact ⟨(measureLogScope e).append ((choicePrefixScope e).append (choiceTailScope e)),
        by simp [measureLog,choicePrefix,choiceTail]⟩
  · exact ⟨(measureLogScope e).append Scoped.empty,by simp [measureLog]⟩

def beforeLog (a : Invocation) :=
  frontLog a.b a.input.q (selectors a.input) (decoded a.input)

theorem beforeSafe (e : Loaded load a) :
    Scoped .linuxRV a.b (beforeLog a) ∧ (beforeLog a).length ≤ 280 := by
  let q := a.input.q
  let tail := adjustLog a.b q (decoded a.input)
  have cap : q.stop ≤ a.b.capacity := a.input.extent
  have body : Scoped .linuxRV a.b (fieldsLog a.b q tail (selectors a.input)) ∧
      (fieldsLog a.b q tail (selectors a.input)).length ≤ 77+(77+(77+8)) := by
    unfold fieldsLog
    apply roundSafe e _ _ _ _ _ _ cap (smallWidths _ _) (by decide)
    intro j us small
    unfold offsetLog
    apply roundSafe e _ _ _ _ _ _ cap small (by decide)
    intro k vs small'
    unfold lengthLog
    apply roundSafe e _ _ _ _ _ _ cap small' (by decide)
    exact fun _ _ _ => adjustSafe e q _
  refine ⟨(((pushLogScope e).append (unpackLogScope e)).append (beginLogScope e)).append body.1,?_⟩
  have sz := body.2
  unfold tail q at sz
  simp only [beforeLog,frontLog,List.length_append,pushLog,unpackLog,beginLog,List.length_cons,List.length_nil]
  omega

end Quic.FrameStream.RISCV64
