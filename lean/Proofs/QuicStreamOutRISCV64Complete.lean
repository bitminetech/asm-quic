import Expected.QuicStreamOutMachine
import Proofs.QuicStreamOutRoute
import Proofs.QuicStreamOutRISCV64Engine
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Scheduler

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap .linuxRV} {d : Invocation} {q' : Quic.StreamOut.State}


noncomputable def fullLog (a : Invocation) (ring : Load .linuxRV) (xs : List (Observation Log)) :=
  (prefixLog RetryLog a.b a.calls ring ++
    ((resetFlagLog a.b).map Observation.step ++ xs)) ++ exitLog Log a.b

structure Complete (a : Invocation) {layout : WriterMap .linuxRV} {ring : Load .linuxRV}
    (img : Images a layout ring) (xs : List (Observation Log)) (t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b (children img) (fullLog a ring xs) a.initial t
  footprint : StreamIndex.Registered.Footprint .linuxRV (indexKey .linuxRV a.b a.calls)
  bound : cost (chargeLog .linuxRV) (fullLog a ring xs) ≤ budget a.b.q
  seen : DataObserved a layout ring (afterControls a.b (bytes a a.initial)) xs
  abi : restores a t
  value : t.regs.get? .x10 = some 0
  delivered : Delivery a.b (byteView (bytes a a.initial)) (finalState a.b (bytes a a.initial))
    0 (wordAt (bytes a t)) (byteView (bytes a t))
  keep : DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t)
  first : First engine .linuxRV a.b (children img) a.initial t
  unique : ∀ u, First engine .linuxRV a.b (children img) a.initial u → t = u

theorem indexKey_eq (e : Loaded l a) : indexKey .linuxRV a.b a.calls = lookupKey a.b := by
  rw [lookupKey,resume_eq e .lookup]
  rfl

theorem singleRun (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t := by
  obtain ⟨v,head,sched,safe,limit⟩ := throughControls e img.index img.gate img.put img.record
    img.mark (retryChildren a layout ring)
  obtain ⟨u,xs,body,seen,bound,done⟩ := throughData e img (Scheduled.toData e sched)
  obtain ⟨t,tail,abi,value,delivered,keep⟩ := completeExit e (children img) done
  have route : Route engine .linuxRV a.b (children img) (fullLog a ring xs) a.initial t :=
    .append (.append head body) tail
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic abi.1
  refine ⟨xs,t,route,by rw [indexKey_eq e];exact safe,?_,seen,abi,value,delivered,keep,first,unique⟩
  have start : cost (chargeLog .linuxRV) (prefixLog RetryLog a.b a.calls ring) ≤ 1459 :=
    limit (retryCost .linuxRV)
  have reset : (resetFlagLog a.b).length ≤ 5 := Nat.le_of_ble_eq_true rfl
  have last := exitCost (chargeLog .linuxRV) a.b
  rw [fullLog,costAppend,costAppend,costAppend,costSteps,budget]
  omega

theorem pairedRuns {img : Images a layout ring} {img' : Images d layout ring}
    {xs ys : List (Observation Log)} {t u : RAMMachine} (agree : WriterAgreement a d layout)
    (packet : ∀ i < 160, packetAt a.b (byteView (bytes a a.initial)) i =
      packetAt a.b (byteView (bytes d d.initial)) i)
    (left : Complete a img xs t) (right : Complete d img' ys u) :
    fullLog a ring xs = fullLog d ring ys := by
  have states : Same (afterControls a.b (bytes a a.initial))
      (afterControls d.b (bytes d d.initial)) := by
    rw [← agree.buffers]
    exact afterControls_same packet
  rw [DataObserved.paired agree states left.seen right.seen]
  unfold fullLog
  rw [agree.buffers,agree.calls]

end Quic.StreamOut.RISCV64
