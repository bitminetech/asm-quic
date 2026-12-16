import Proofs.QuicDiscardSpaceOutcome
import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreeChild
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

def Cleanable (a : Invocation) (u : RAMMachine) : Prop :=
  ∀ out, Same (buffers a).extent out
    (rearm (clear (arena a u) (req a)) (req a).connection) →
    Detailed a.input (requestBytes (bytes a a.initial) (buffers a)) out

theorem Retired.release_both (h : Retired a s) (e : Loaded l a) (z : FreeEnv a d)
    (live : repeated a = false) :
    ∃ t u next, Transition (topology a.input.heap) (send (arena a a.initial) (req a)) next ∧
      ReleaseRun a d .send s t (topology a.input.heap) (send (arena a a.initial) (req a)) ∧
      ReleaseRun a d .receive t u next (receive (arena a a.initial) (req a)) ∧
      TimerBytes (req a) (arena a u) (arena a s) ∧
      FreeReturn a .receive u ∧ Cleanable a u := by
  let arg := requestBytes (bytes a a.initial) (buffers a)
  let m := arena a a.initial
  let loan : Loan m (buffers a).extent (req a) := a.input
  obtain ⟨h0,start,top,shape,preserved,tx,rx,readTx,readRx⟩ :=
    retired_heap loan live (arg := arg) rfl h.state
  obtain ⟨b,setup⟩ := start_tx e h.point
  obtain ⟨t,runT,afterT,effT⟩ := setup.release e z h0 tx readTx
  obtain ⟨nextRx,h1,start1,top1,step,grant1,kept1⟩ :=
    second_grant loan live h0 start tx rx readRx effT
  obtain ⟨c,setup2⟩ := start_rx e afterT.point
  obtain ⟨u,runR,afterR,effR⟩ := setup2.release e z h1 grant1 nextRx
  obtain ⟨h2,start2,top2,stepR,kept2⟩ := release_heap h1 grant1 effR
  have stable := (TimerBytes.release loan h1 (start1.trans start) grant1 effR).trans
    (TimerBytes.release loan h0 start tx effT)
  rw [shape] at step runT
  refine ⟨t,u,topology h1,step,runT,runR,stable,afterR,?_⟩
  intro out effect
  obtain ⟨h3,start3,top3,shape3,kept3⟩ := finish loan h2 (start2.trans (start1.trans start)) effect
  change Detailed loan arg out
  refine ⟨?_,h3,start3.trans (start2.trans (start1.trans start)),
    top3.trans (top2.trans (top1.trans top)),.inr ⟨live,topology h1,step,?_⟩,fun off => ?_⟩
  · exact .discard (marked := mark m (req a)) (retired := arena a s) (sent := arena a t)
      (released := arena a u) (cleared := clear (arena a u) (req a)) live
      (fun _ _ => rfl) h.state ⟨h0,tx,effT⟩ ⟨h1,grant1,effR⟩ (fun _ _ => rfl) effect
  · rw [shape3]; exact stepR
  · rw [kept3,kept2,kept1,preserved]
    have notDone : discarded m (req a) = false := live
    unfold Retained
    simp only [notDone,Bool.false_eq_true,false_or]
    exact ⟨fun ⟨r,j,b⟩ => ⟨⟨j,r⟩,b⟩,fun ⟨⟨j,r⟩,b⟩ => ⟨r,j,b⟩⟩

end Quic.DiscardSpace.Machine.RISCV64
