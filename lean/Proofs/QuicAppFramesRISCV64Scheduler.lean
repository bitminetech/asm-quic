import Proofs.QuicAppFramesReturnedGate
import Proofs.QuicStreamOutRISCV64Complete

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


theorem exitWithGate (e : Loaded l a) (c : Children RAMMachine)
    (h : DataAt l a s 998 q) :
    ∃ t, Route engine .linuxRV a.b c (exitLog c.Log a.b) s t ∧ restores a t ∧
      HasWord t 10 0 ∧
      Delivery a.b (byteView (bytes a a.initial)) q 0 (wordAt (bytes a t)) (byteView (bytes a t)) ∧
      DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t) ∧ GateValues a.b (bytes a t) q.gate := by
  obtain ⟨active,m,bank,data⟩ := h
  obtain ⟨u,head,ready,status,reportedEq⟩ := reportExit e c active bank
  obtain ⟨t,tailPath,restore,result,same⟩ := epilogue e ready c status
  refine ⟨t,head.append tailPath,restore,result,?_⟩
  rw [same]
  obtain ⟨delivered,keep⟩ := data.delivery e.geometry bank reportedEq
  exact ⟨delivered,keep,data.returnedGate e.geometry bank reportedEq⟩

theorem singleRunWithGate (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t ∧ GateValues a.b (bytes a t) (finalState a.b (bytes a a.initial)).gate := by
  obtain ⟨v,head,sched,safe,limit⟩ := throughControls e img.index img.gate img.put img.record
    img.mark (retryChildren a layout ring)
  obtain ⟨u,xs,body,seen,bound,done⟩ := throughData e img (Scheduled.toData e sched)
  obtain ⟨t,tail,abi,value,delivered,keep,gate⟩ := exitWithGate e (children img) done
  have route : Route engine .linuxRV a.b (children img) (fullLog a ring xs) a.initial t :=
    .append (.append head body) tail
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic abi.1
  refine ⟨xs,t,⟨route,by rw [indexKey_eq e];exact safe,?_,seen,abi,value,delivered,keep,first,unique⟩,gate⟩
  have start : cost (chargeLog .linuxRV) (prefixLog RetryLog a.b a.calls ring) ≤ 1459 :=
    limit (retryCost .linuxRV)
  have reset : (resetFlagLog a.b).length ≤ 5 := Nat.le_of_ble_eq_true rfl
  have last := exitCost (chargeLog .linuxRV) a.b
  rw [fullLog,costAppend,costAppend,costAppend,costSteps,budget]
  omega

end Quic.StreamOut.RISCV64
