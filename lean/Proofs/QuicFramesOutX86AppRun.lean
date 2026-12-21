import Proofs.QuicFramesOutAppReturn
import Proofs.QuicAppFramesX86Complete
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile}

theorem runForFramesOut (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t ∧ Framed a t ∧ Retained a.b (bytes t.mem) (answer a.b (bytes a.initial.mem)) := by
  obtain ⟨v,m,beg,atIndex,data,early⟩ := openStreams e img
  obtain ⟨u,out,xs,run,seen,bound,active,bank,done⟩ :=
    walkStreams e img.index img.writer (fun _ h => h) e.geometry.unique data atIndex
  obtain ⟨r,path,ready,code,reply⟩ := reportExit e (children img) active bank
  obtain ⟨t,last,abi,value,mem⟩ := epilogue e ready (children img) code
  obtain ⟨delivered,keep⟩ := done.delivery e.geometry bank
    (u := (bytes t.mem)) (by rw [mem];exact reply)
  have kept := done.retained e.geometry bank
    (u := (bytes t.mem)) (by rw [mem];exact reply)
  have route : Route engine os.profile a.b (children img) (fullLog a ring xs) a.initial t :=
    .append beg (.append (embedRoute img run) (.append path last))
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  have frame : Framed a t := by
    unfold Framed
    rw [mem]
    exact ready.frame
  refine ⟨xs,t,⟨route,?_,seen,abi,value,delivered,keep,first,unique⟩,frame,kept⟩
  have tail : cost (chargeLog os.profile) (exitLog a) ≤ 40 := by
    rw [exitLog,costAppend,costSteps,costSteps]
    exact Nat.le_of_ble_eq_true rfl
  rw [fullLog,costAppend,costAppend,costRelabel embed (streamCharge os.profile) _ (fun _ => rfl),budget]
  omega

end Quic.AppFrames.X86_64
