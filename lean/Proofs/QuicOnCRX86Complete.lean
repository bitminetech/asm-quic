import Proofs.QuicOnCRX86Leave
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



theorem safeEnds (e : Loaded load a) :
    Safe os.profile a.b (front a.b) ∧ Safe os.profile a.b (rear a.b) := by
  obtain ⟨c8,c16,ret,_⟩ := savedSpace e
  constructor
  · unfold front
    refine Safe.cons ⟨fetchIsInside e 0 1 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inr c8
    refine Safe.cons ⟨fetchIsInside e 1 1 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inr c16
    refine Safe.cons ⟨fetchIsInside e 2 4 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inl e.geometry.upper
    refine Safe.cons ⟨fetchIsInside e 6 3 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inl e.geometry.lo
    exact Safe.nil
  · unfold rear
    refine Safe.cons ⟨fetchIsInside e 457 3 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inl e.geometry.answerCell
    refine Safe.cons (noData e 460 7 (by decide) (by decide)) ?_
    refine Safe.cons ⟨fetchIsInside e 467 1 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inr (.inr (savedStack e c16))
    refine Safe.cons ⟨fetchIsInside e 468 1 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inr (.inr (savedStack e c8))
    refine Safe.cons ⟨fetchIsInside e 469 1 (by decide) (by decide),?_⟩ ?_
    · intro op hit
      rcases List.mem_singleton.mp hit with rfl
      exact .inr (.inr ret)
    exact Safe.nil

def whole (b : Buffers) (es : List Event) := front b ++ es ++ rear b

theorem finish {other : Bytes} {es : List Event} {v : Nat} (e : Loaded load a)
    (it : Itinerary (events a.b) a.b (wire a) other .start (.publish v) es)
    (bound : es.length ≤ blockBudget * 20) (hv : v < 2^64) :
    ∃ t, Completed (machine os) a t (whole a.b es) v := by
  obtain ⟨_,first,beginning⟩ := enter e
  obtain ⟨_,middle,last,safe⟩ := executeItinerary e it beginning
  obtain ⟨_,final,done⟩ := leave e last hv
  obtain ⟨left,right⟩ := safeEnds e
  refine ⟨_,done,⟨(first.append middle).append final,(left.append safe).append right⟩,?_⟩
  simp only [whole,List.length_append,front,rear,List.length_cons,List.length_nil]
  unfold blockBudget at bound
  unfold budget
  omega

theorem paired {d : Invocation os} {l : Load os.profile} (e : Loaded load a) (f : Loaded l d)
    (pub : Public (machine os) a d) :
    ∃ t u es, Completed (machine os) a t es (reference (body (machine os) a)) ∧
      Completed (machine os) d u es (reference (body (machine os) a)) := by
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

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) deterministic
  · exact fun _ _ e => e.geometry
  · exact fun _ _ _ _ e f pub => paired e f pub

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.OnCR.X86_64
