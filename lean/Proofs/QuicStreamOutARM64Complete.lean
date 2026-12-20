import Expected.QuicStreamOutMachine
import Proofs.QuicStreamOutRoute
import Proofs.QuicStreamOutARM64Engine
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Scheduler

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap os.profile} {d : Invocation os} {q' : Quic.StreamOut.State}


noncomputable def fullLog (a : Invocation os) (ring : Load os.profile) (xs : List (Observation Log)) :=
  (prefixLog RetryLog os.profile a.b a.calls ring ++
    ((resetFlagLog a.b).map Observation.step ++ xs)) ++ exitLog Log os.profile a.b

structure Complete (a : Invocation os) {layout : WriterMap os.profile} {ring : Load os.profile}
    (img : Images a layout ring) (xs : List (Observation Log)) (t : Arm64.State) : Prop where
  route : Route engine os.profile a.b (children img) (fullLog a ring xs) a.initial t
  footprint : StreamIndex.Registered.Footprint os.profile (indexKey os.profile a.b a.calls)
  bound : cost (chargeLog os.profile) (fullLog a ring xs) ≤ budget a.b.q
  seen : DataObserved a layout ring (afterControls a.b (bytes a.initial.mem)) xs
  abi : restores a t
  value : reg t 0 = 0
  delivered : Delivery a.b (byteView (bytes a.initial.mem)) (finalState a.b (bytes a.initial.mem))
    0 (wordAt (bytes t.mem)) (byteView (bytes t.mem))
  keep : DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem)
  first : First engine os.profile a.b (children img) a.initial t
  unique : ∀ u, First engine os.profile a.b (children img) a.initial u → t = u

theorem indexKey_eq (e : Loaded l a) : indexKey os.profile a.b a.calls = lookupKey a.b := by
  rw [lookupKey,resume_eq e .lookup]
  cases os <;> rfl

theorem singleRun (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t := by
  obtain ⟨v,head,sched,safe,limit⟩ := throughControls e img.index img.gate img.put img.record
    img.mark (retryChildren a layout ring)
  obtain ⟨u,xs,body,seen,bound,done⟩ := throughData e img (Scheduled.toData e sched)
  obtain ⟨t,tail,abi,value,delivered,keep⟩ := completeExit e (children img) done
  have route : Route engine os.profile a.b (children img) (fullLog a ring xs) a.initial t :=
    .append (.append head body) tail
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨xs,t,route,by rw [indexKey_eq e];exact safe,?_,seen,abi,value,delivered,keep,first,unique⟩
  have start : cost (chargeLog os.profile) (prefixLog RetryLog os.profile a.b a.calls ring) ≤ 1459 :=
    limit (retryCost os.profile)
  have reset : (resetFlagLog a.b).length ≤ 5 := Nat.le_of_ble_eq_true rfl
  have last := exitCost (chargeLog os.profile) os.profile a.b
  rw [fullLog,costAppend,costAppend,costAppend,costSteps,budget]
  omega

theorem pairedRuns {img : Images a layout ring} {img' : Images d layout ring}
    {xs ys : List (Observation Log)} {t u : Arm64.State} (agree : WriterAgreement a d layout)
    (packet : ∀ i < 160, packetAt a.b (byteView (bytes a.initial.mem)) i =
      packetAt a.b (byteView (bytes d.initial.mem)) i)
    (left : Complete a img xs t) (right : Complete d img' ys u) :
    fullLog a ring xs = fullLog d ring ys := by
  have states : Same (afterControls a.b (bytes a.initial.mem))
      (afterControls d.b (bytes d.initial.mem)) := by
    rw [← agree.buffers]
    exact afterControls_same packet
  rw [DataObserved.paired agree states left.seen right.seen]
  unfold fullLog
  rw [agree.buffers,agree.calls]

end Quic.StreamOut.ARM64
