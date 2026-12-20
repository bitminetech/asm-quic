import Proofs.QuicAppFramesARM64Opening
import Proofs.QuicAppFramesARM64Engine
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile}

def exitLog (a : Invocation os) : List (Observation Log) :=
  (reportLog os.profile a.b).map Observation.step ++ (restoreLog os.profile a.b).map Observation.step

noncomputable def fullLog (a : Invocation os) (ring : Load os.profile) (xs : List (Observation StreamLog)) :=
  prefixLog a ring ++ (xs.map (relabel embed) ++ exitLog a)

structure Complete (a : Invocation os) {layout : WriterMap os.profile} {ring : Load os.profile}
    (img : Images a layout ring) (xs : List (Observation StreamLog)) (t : Arm64.State) : Prop where
  route : Route engine os.profile a.b (children img) (fullLog a ring xs) a.initial t
  bound : cost (chargeLog os.profile) (fullLog a ring xs) ≤ budget a.b
  seen : Walk a layout ring a.b.slots (controlled a.b (bytes a.initial.mem)) xs
  abi : restores a t
  value : reg t 0 = 0
  delivered : Delivery a.b (byteView (bytes a.initial.mem)) (answer a.b (bytes a.initial.mem)) 0 (wordAt (bytes t.mem)) (byteView (bytes t.mem))
  keep : DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem)
  first : First engine os.profile a.b (children img) a.initial t
  unique : ∀ u, First engine os.profile a.b (children img) a.initial u → t = u

theorem singleRun (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t := by
  obtain ⟨v,m,beg,atIndex,data,early⟩ := openStreams e img
  obtain ⟨u,out,xs,run,seen,bound,active,bank,done⟩ :=
    walkStreams e img.index img.writer (fun _ h => h) e.geometry.unique data atIndex
  obtain ⟨r,path,ready,code,reply⟩ := reportExit e (children img) active bank
  obtain ⟨t,last,abi,value,mem⟩ := epilogue e ready (children img) code
  obtain ⟨delivered,keep⟩ := done.delivery e.geometry bank
    (u := (bytes t.mem)) (by rw [mem];exact reply)
  have route : Route engine os.profile a.b (children img) (fullLog a ring xs) a.initial t :=
    .append beg (.append (embedRoute img run) (.append path last))
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨xs,t,route,?_,seen,abi,value,delivered,keep,first,unique⟩
  have tail : cost (chargeLog os.profile) (exitLog a) ≤ 40 := by
    rw [exitLog,costAppend,costSteps,costSteps]
    exact Nat.le_of_ble_eq_true rfl
  rw [fullLog,costAppend,costAppend,costRelabel embed (streamCharge os.profile) _ (fun _ => rfl),budget]
  omega

end Quic.AppFrames.ARM64
