import Proofs.QuicSegmentAddRISCV64Run
import Proofs.QuicSegmentAddRISCV64Begin
import Proofs.QuicSegmentAddRISCV64Engine


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def trace (b : Buffers) (q : Request) (ms : List Move) :=
  (pushLog b ++ beginLog b).map Observation.step ++ ms.flatMap (moveTrace b q)

theorem totalFramed (e : Loaded load a) {ms : List Move} (plan : Plan a.x ms) :
    ∃ t, Completed machine a t (trace a.b a.x.request ms) ∧ Framed a t := by
  obtain ⟨v⟩ := e.input.valid
  obtain ⟨s,p,c⟩ := push_all e
  obtain ⟨u,q,d⟩ := beginPath e c
  obtain ⟨t,path,f,limit⟩ := runWalk e plan (beginCursor v) d
  have before : Route engine .linuxRV a.b (children a)
      ((pushLog a.b ++ beginLog a.b).map Observation.step) a.initial u :=
    .block (p.append q) ((pushScope e).append (beginScope e))
  refine ⟨t,⟨before.append path,?_,⟨f.done.status,?_,f.result⟩,?_,f.done.abi,?_⟩,f.done.frame⟩
  · exact f.done.pc
  · intro j hj
    exact f.state j (by rw [e.input.extent];exact hj)
  · exact f.done.frame.2
  · rw [trace,cost_append,cost_steps]
    have fixed : (pushLog a.b ++ beginLog a.b).length ≤ 40 := by apply Nat.le_of_ble_eq_true;rfl
    have len := (gaps_order (link := StreamDropRx.headField a.x.request.stream)
      (pos := a.x.request.start) (stop := a.x.request.stop) v.ordered).1
    unfold budget remaining at limit
    change _ ≤ fuel a.x
    unfold fuel Request.count
    omega

theorem total (e : Loaded load a) {ms : List Move} (plan : Plan a.x ms) :
    ∃ t, Completed machine a t (trace a.b a.x.request ms) := by
  obtain ⟨t,c,_⟩ := totalFramed e plan
  exact ⟨t,c⟩

theorem verified : Equal (requirements machine) := by
  apply Registered.implements (m := machine) trace deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a ms h plan
    exact total h plan

theorem linux_equal : LinuxExpected := verified

end Quic.SegmentAdd.RISCV64
