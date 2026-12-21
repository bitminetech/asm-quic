import Expected.QuicStreamTellRetired
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamFreeRefinement

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Machine Refinement Completed operations publicKey Resources stateBytes)
open Quic.StreamFree (Shape)

variable {p : Profile} {A S : Type} {b : Buffers} {calls : Calls p} {deps : Dependencies p}
    {m t u initial : Bytes} {q : Request} {s : State} {tx : List Nat} {start : Nat}
    {top : Shape} {slots : List (Nat × Address)} {xs : List Segment}

theorem destructorTotal {machine : Machine p A S}
    (f : Refinement machine) {load a} (entry : machine.entry load a) :
    ∃ r, Completed machine.model load a
      ((operations (publicKey (machine.input a))).flatMap (f.trace (publicKey (machine.input a)))) r ∧
      ∃ out, f.atPhase a .returned out r := by
  have data := (machine.input a).input
  obtain ⟨out, plan, result, live, owns⟩ := StreamFree.scheduled data
  obtain ⟨r, path, endState, scope, length⟩ := f.execute entry plan (f.initial entry)
  obtain ⟨pc, status, abi, view, outside⟩ := f.returned entry endState
  exact ⟨r, ⟨⟨path.forget, pc⟩, status, StreamFree.outcome data.directory result live owns view,
    f.geometry entry, outside, scope, abi, path, Nat.le_trans length (StreamFree.budget _ _ _ _ _)⟩,
    out,endState⟩

def destructorBudget (b : Buffers) (tx : List Nat) (xs : List Segment) :=
  160 + 40*b.layout.prior.length + 2424*(tx.length + xs.length)

theorem destructorBound {d : StreamFree.Registered.Buffers} {input : Resources t d}
    {es : ReleaseLog} (key : publicKey input = releaseKey p b calls deps tx xs top)
    (bound : es.length ≤ 160 + 40*input.layout.prior.length + 2424*(input.tx.length + input.rx.length)) :
    es.length ≤ destructorBudget b tx xs := by
  have l : input.layout = b.layout := congrArg StreamFree.Registered.Public.layout key
  have a : input.tx = tx := congrArg StreamFree.Registered.Public.tx key
  have c : input.rx = xs.map Segment.block := congrArg StreamFree.Registered.Public.rx key
  rw [l,a,c,List.length_map] at bound
  exact bound

theorem destructorResult {d : StreamFree.Registered.Buffers} {input : Resources t d}
    (bank : Installed p b m t slots) (g : Geometry p b)
    (key : publicKey input = releaseKey p b calls deps tx xs top)
    (result : StreamFree.Registered.Outcome input.heap input.layout input.tx input.rx (stateBytes u d)) :
    Retired b (localBytes b m) (localBytes b (retired b m u)) tx xs := by
  have eq : d = releaseArgs p b calls deps := congrArg StreamFree.Registered.Public.buffers key
  subst d
  have l : input.layout = b.layout := congrArg StreamFree.Registered.Public.layout key
  have a : input.tx = tx := congrArg StreamFree.Registered.Public.tx key
  have c : input.rx = xs.map Segment.block := congrArg StreamFree.Registered.Public.rx key
  have source := input.input
  rw [l,a,c] at result source
  exact ⟨localBytes b t,localBytes b u,bank.view g,retiredView b m u,input.heap,source,result⟩

end Quic.StreamTell.Registered
