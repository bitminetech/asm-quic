import Proofs.QuicSegmentAddARM64Run
import Proofs.QuicSegmentAddARM64Begin
import Proofs.QuicSegmentAddARM64Engine


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def trace (os : OS) (b : Buffers) (q : Request) (ms : List Move) :=
  (pushLog b ++ beginLog b).map Observation.step ++ ms.flatMap (moveTrace os b q)

theorem totalFramed (e : Loaded load a) {ms : List Move} (plan : Plan a.x ms) :
    ∃ t, Completed (machine os) a t (trace os a.b a.x.request ms) ∧ Framed a t := by
  obtain ⟨v⟩ := e.input.valid
  obtain ⟨s,p,c⟩ := push_all e
  obtain ⟨u,q,d⟩ := beginPath e c
  obtain ⟨t,path,f,limit⟩ := runWalk e plan (beginCursor v) d
  have before : Route engine os.profile a.b (children a)
      ((pushLog a.b ++ beginLog a.b).map Observation.step) a.initial u :=
    .block (p.append q) ((pushScope e).append (beginScope e))
  refine ⟨t,⟨before.append path,?_,⟨f.done.status,?_,f.result⟩,?_,f.done.abi,?_⟩,f.done.frame⟩
  · exact congrArg some f.done.pc
  · intro j hj
    exact f.state j (by rw [e.input.extent];exact hj)
  · exact f.done.frame.outside
  · rw [trace,cost_append,cost_steps]
    have fixed : (pushLog a.b ++ beginLog a.b).length ≤ 40 := by apply Nat.le_of_ble_eq_true;rfl
    have len := (gaps_order (link := StreamDropRx.headField a.x.request.stream)
      (pos := a.x.request.start) (stop := a.x.request.stop) v.ordered).1
    unfold budget remaining at limit
    change _ ≤ fuel a.x
    unfold fuel Request.count
    omega

theorem total (e : Loaded load a) {ms : List Move} (plan : Plan a.x ms) :
    ∃ t, Completed (machine os) a t (trace os a.b a.x.request ms) := by
  obtain ⟨t,c,_⟩ := totalFramed e plan
  exact ⟨t,c⟩

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply Registered.implements (m := (machine os)) (trace os) deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a ms h plan
    exact total h plan

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.SegmentAdd.ARM64
