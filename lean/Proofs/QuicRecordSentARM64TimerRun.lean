import Proofs.QuicRecordSentTimerDispatch
import Proofs.QuicRecordSentARM64TimerAdmit

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


structure TimerResult (h : TimerReady a s) (e : Loaded load a) (es : List (Address × List (Address × Nat) × List (Address × Nat))) (t : State) : Prop where
  witness : SetLossTimer.RFC9002.Registered.Witness (SetLossTimer.RFC9002.ARM64.registered (timerOS os)) (timerCall h e) t es
  pc : t.pc = a.b.timerRet os.profile
  abi : SetLossTimer.RFC9002.ARM64.Abi (timerCall h e) t
  output : SetLossTimer.RFC9002.ARM64.Output (timerCall h e) t (SetLossTimer.RFC9002.choose a.x.timer)
  bound : es.length ≤ 365

theorem TimerReady.checked (h : TimerReady a s) (e : Loaded load a) (cov : coverage os) :
    ∃ es t, TimerResult h e es t ∧
      Route engine os.profile a.b (children a) [.timerPairs es] s t := by
  have adm := h.enter_timer e
  have base : (timerCall h e).load.base = a.b.timer := (timer_base a).trans e.located.timer.symm
  have ret : (timerCall h e).load.ret = a.b.timerRet os.profile := (timer_ret a).trans e.located.resume.symm
  have inputs : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).inputs (timerCall h e) = a.x.timer := h.config e
  obtain ⟨t,es,w,raw,pc,abi,output,limit,unique⟩ :=
    timerDispatch (SetLossTimer.RFC9002.ARM64.registered (timerOS os)) cov.2.2.2 (timerCall h e) adm _ _ base ret a.x inputs
  have bound : SetLossTimer.RFC9002.Registered.steps (timerOS os).profile = 365 := by cases os <;> rfl
  exact ⟨es,t,⟨w,Option.some.inj pc,abi,output,Nat.le_trans limit (Nat.le_of_eq bound)⟩,
    .call .timer (congrArg some h.pc) raw
      ⟨cov,timerCall h e,rfl,rfl,inputs,adm,w⟩
      unique⟩

end Quic.RecordSent.ARM64
