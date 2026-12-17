import Expected.QuicConnFreeMachine
import Proofs.QuicConnFreeSchedule
import Proofs.QuicConnFreeDeterminism
import Proofs.QuicConnFreeBaseline

namespace Quic.ConnFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree.Registered (Event)

variable {profile : Profile} {A S : Type}

noncomputable def operations (key : Public) : List Action :=
  schedule key.buffers.extent key.layout key.fields
    ⟨key.heapStart, key.heapTop, key.topology, key.lists⟩ key.members

structure Refinement (machine : Machine profile A S) where
  atPhase : A → Phase → Bytes → S → Prop
  trace : Public → Action → List Event
  deterministic : Deterministic machine.cpu
  geometry : ∀ {load a}, machine.entry load a → Geometry profile (machine.buffers a)
  initial : ∀ {load a}, machine.entry load a →
    atPhase a .enter (stateBytes (machine.memory a (machine.initial a)) (machine.buffers a))
      (machine.initial a)
  segment : ∀ {load a pc m op next out s}, machine.entry load a →
    Segment (machine.input a).layout (machine.buffers a).extent (machine.input a).fields
      pc m op next out → atPhase a pc m s →
    let es := trace (publicKey (machine.input a)) op
    ∃ u, Path machine.cpu profile (machine.buffers a) (machine.check a) es s u ∧
      atPhase a next out u ∧ (∀ e ∈ es, inScope profile (machine.buffers a) e) ∧
      es.length ≤ charge op
  returned : ∀ {load a out r}, machine.entry load a → atPhase a .returned out r →
    let p := machine.buffers a
    machine.cpu.pc r = some p.ret ∧ machine.status r = ConnFree.status ∧
    machine.abi load a r ∧
    (∀ i < p.extent, stateBytes (machine.memory a r) p i = out i) ∧
    ∀ v : Address, untouched profile p v →
      machine.memory a r v.toNat = machine.memory a (machine.initial a) v.toNat

variable {machine : Machine profile A S}

theorem Refinement.execute (f : Refinement machine)
    {load a pc m ops next out s} (entry : machine.entry load a)
    (plan : Plan (machine.input a).layout (machine.buffers a).extent (machine.input a).fields
      pc m ops next out) (initial : f.atPhase a pc m s) :
    let es := ops.flatMap (f.trace (publicKey (machine.input a)))
    ∃ u, Path machine.cpu profile (machine.buffers a) (machine.check a) es s u ∧
      f.atPhase a next out u ∧ (∀ e ∈ es, inScope profile (machine.buffers a) e) ∧
      es.length ≤ (ops.map charge).sum := by
  induction plan generalizing s with
  | nil => exact ⟨s, .nil s, initial, by simp, by simp⟩
  | cons step _ ih =>
    obtain ⟨t, run, mid, allowed, bound⟩ := f.segment entry step initial
    obtain ⟨u, rest, final, scope, length⟩ := ih mid
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    refine ⟨u, run.append rest, final, ?_, ?_⟩
    · intro e mem
      exact (List.mem_append.mp mem).elim (allowed e) (scope e)
    · rw [List.length_append]
      exact Nat.add_le_add bound length

theorem outcome {m out actual : Bytes} {n : Nat} {h : Heap m n} {l : Layout}
    {f : Fields} {ss : List Member} (data : Input l h f ss) (result : Result l n f ss m out)
    (owns : ∃ g : Heap out n, Transfer h g (owned l f ss)) (view : ∀ i < n, actual i = out i) :
    Outcome h l f ss actual := by
  obtain ⟨g, tr⟩ := owns
  refine ⟨⟨out, result, view⟩, ?_, StreamDropRx.viewHeap g view, tr.start, tr.top, tr.allocation⟩
  obtain ⟨_, last, _, _, rfl⟩ := result
  have limits := Layout.bounds data.directory.bounds
  have extent := h.containsHeap.2
  exact (StreamDropRx.view_read view (at_ := l.used) (width := 4)
    (by unfold Layout.used; omega)).trans (finish_words l last).1

theorem Refinement.total (f : Refinement machine) {load a} (entry : machine.entry load a) :
    ∃ r, Completed machine.model load a
      ((operations (publicKey (machine.input a))).flatMap (f.trace (publicKey (machine.input a)))) r := by
  have data := (machine.input a).input
  obtain ⟨out, plan, result, owns⟩ := scheduled data
  obtain ⟨r, path, endState, scope, length⟩ := f.execute entry plan (f.initial entry)
  obtain ⟨pc, status, abi, view, outside⟩ := f.returned entry endState
  exact ⟨r, ⟨path.forget, pc⟩, status, outcome data result owns view,
    f.geometry entry, outside, scope, abi, path, Nat.le_trans length (budget _ _ _ _ _)⟩

theorem Refinement.equal (f : Refinement machine) : Equal (requirements machine.model) := by
  have unique : ∀ (load : Load profile) (a : A) es (r : S) es' (r' : S),
      machine.entry load a → Completed machine.model load a es r →
      machine.model.run load a es' r' → es = es' ∧ r = r' := by
    intro load a es r es' r' entry completed run
    exact Path.first_return (f.geometry entry) f.deterministic completed.ran.1 run.1
      completed.ran.2 run.2
  apply implements _ unique
  · intro l a es r l' a' es' r' e c e' c' key
    obtain ⟨t, done⟩ := f.total e
    obtain ⟨t', done'⟩ := f.total e'
    have x := (unique l a _ _ _ _ e done c.ran).1
    have y := (unique l' a' _ _ _ _ e' done' c'.ran).1
    change publicKey (machine.input a) = publicKey (machine.input a') at key
    rw [← x, ← y, key]
  · intro l a e
    obtain ⟨r, done⟩ := f.total e
    exact ⟨_, r, done⟩

end Quic.ConnFree.Registered
