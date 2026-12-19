import Proofs.QuicOnCRRISCV64Leave
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem safeEnds (e : Loaded load a) :
    Safe .linuxRV a.b (front a.b) ∧ Safe .linuxRV a.b (rear a.b) := by
  constructor
  · unfold front
    refine Safe.cons ⟨fetchIsInside e 0 4 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inl e.geometry.upper
    refine Safe.cons ⟨fetchIsInside e 2 2 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inl e.geometry.lo
    exact Safe.nil
  · unfold rear
    refine Safe.cons ⟨fetchIsInside e 332 4 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inl e.geometry.answerCell
    refine Safe.cons (noData e 336 4 (by decide) (by decide)) ?_
    refine Safe.cons (noData e 338 2 (by decide) (by decide)) ?_
    exact Safe.nil

def whole (b : Buffers) (es : List Event) := front b ++ es ++ rear b

theorem finish {other : Bytes} {es : List Event} {v : Nat} (e : Loaded load a)
    (it : Itinerary (events a.b) a.b (wire a) other .start (.publish v) es)
    (bound : es.length ≤ blockBudget * 20) (hv : v < 2^64) :
    ∃ t, Completed machine a t (whole a.b es) v := by
  obtain ⟨_,first,beginning⟩ := enter e
  obtain ⟨_,middle,last,safe⟩ := executeItinerary e it beginning
  obtain ⟨_,final,done⟩ := leave e last hv
  obtain ⟨left,right⟩ := safeEnds e
  refine ⟨_,done,⟨(first.append middle).append final,(left.append safe).append right⟩,?_⟩
  simp only [whole,List.length_append,front,rear,List.length_cons,List.length_nil]
  unfold blockBudget at bound
  unfold budget
  omega

theorem paired {d : Invocation} {l : Load .linuxRV} (e : Loaded load a) (f : Loaded l d)
    (pub : Public machine a d) :
    ∃ t u es, Completed machine a t es (reference (body machine a)) ∧
      Completed machine d u es (reference (body machine a)) := by
  have same : a.b = d.b := pub.1
  have agree : SameWire a.b (wire a) (wire d) := pub.2
  obtain ⟨es,it,bound⟩ := bodyItinerary (m := original a) e.geometry agree
    (events a.b) (eventBound a.b)
  let v := reference (a.b.body (original a))
  have hv : v < 2^64 := smallResult _
  obtain ⟨t,done⟩ := finish e it bound hv
  have twin : Itinerary (events d.b) d.b (wire d) (wire a) .start (.publish v) es := by
    rw [← same]
    exact it.mirror
  obtain ⟨u,other⟩ := finish f twin bound hv
  rw [← same] at other
  exact ⟨t,u,_,done,other⟩

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) deterministic
  · exact fun _ _ e => e.geometry
  · exact fun _ _ _ _ e f pub => paired e f pub

theorem linux_equal : LinuxExpected := verified

end Quic.OnCR.RISCV64
