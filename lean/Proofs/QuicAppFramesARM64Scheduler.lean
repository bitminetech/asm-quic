import Proofs.QuicAppFramesReturnedGate
import Proofs.QuicStreamOutARM64Complete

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


theorem exitWithGate (e : Loaded l a) (c : Children Arm64.State)
    (h : DataAt a s 1216 q) :
    ∃ t, Route engine os.profile a.b c (exitLog c.Log os.profile a.b) s t ∧ restores a t ∧
      reg t 0 = 0 ∧
      Delivery a.b (byteView (bytes a.initial.mem)) q 0 (wordAt (bytes t.mem)) (byteView (bytes t.mem)) ∧
      DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem) ∧ GateValues a.b (bytes t.mem) q.gate ∧
      (∀ v n, a.initial.mem.canRead v n = true → t.mem.canRead v n = true) := by
  obtain ⟨active,m,bank,data⟩ := h
  obtain ⟨u,head,ready,status,reportedEq⟩ := reportExit e c active bank
  obtain ⟨t,tailPath,restore,result,same⟩ := epilogue e ready c status
  refine ⟨t,head.append tailPath,restore,result,?_⟩
  rw [same]
  obtain ⟨delivered,keep⟩ := data.delivery e.geometry bank reportedEq
  exact ⟨delivered,keep,data.returnedGate e.geometry bank reportedEq,ready.frame.readable⟩

theorem singleRunWithGate (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t ∧ GateValues a.b (bytes t.mem) (finalState a.b (bytes a.initial.mem)).gate ∧
      (∀ v n, a.initial.mem.canRead v n = true → t.mem.canRead v n = true) := by
  obtain ⟨v,head,sched,safe,limit⟩ := throughControls e img.index img.gate img.put img.record
    img.mark (retryChildren a layout ring)
  obtain ⟨u,xs,body,seen,bound,done⟩ := throughData e img (Scheduled.toData e sched)
  obtain ⟨t,tail,abi,value,delivered,keep,gate,read⟩ := exitWithGate e (children img) done
  have route : Route engine os.profile a.b (children img) (fullLog a ring xs) a.initial t :=
    .append (.append head body) tail
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨xs,t,⟨route,by rw [indexKey_eq e];exact safe,?_,seen,abi,value,delivered,keep,first,unique⟩,gate,read⟩
  have start : cost (chargeLog os.profile) (prefixLog RetryLog os.profile a.b a.calls ring) ≤ 1459 :=
    limit (retryCost os.profile)
  have reset : (resetFlagLog a.b).length ≤ 5 := Nat.le_of_ble_eq_true rfl
  have last := exitCost (chargeLog os.profile) os.profile a.b
  rw [fullLog,costAppend,costAppend,costAppend,costSteps,budget]
  omega

end Quic.StreamOut.ARM64
