import Expected.QuicRecordSentMachine
import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentARM64TimerControl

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


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List (Address × List (Address × Nat) × List (Address × Nat))}


def TimerPlan (a : Invocation os) (es : List (Address × List (Address × Nat) × List (Address × Nat))) : Prop :=
  ∃ (load : Load os.profile) (s t : State) (h : TimerReady a s) (e : Loaded load a),
    TimerResult h e es t

theorem timer_same {b : Invocation os} {fs : List (Address × List (Address × Nat) × List (Address × Nat))}
    (cov : coverage os) (left : TimerPlan a es) (right : TimerPlan b fs)
    (ptr : a.b = b.b) (pub : Public a.x b.x) (yes : a.x.eliciting) : es = fs := by
  obtain ⟨_,s,t,h,e,r⟩ := left
  obtain ⟨_,u,v,k,d,z⟩ := right
  have schedule : SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.ARM64.registered (timerOS os)) :=
    cov.2.2.2.publicControlAndAddresses
  refine schedule (timerCall h e) (timerCall k d) (h.enter_timer e) (k.enter_timer d) ?_
    es fs r.witness.plan z.witness.plan
  have config := (h.config e).trans ((pub.timer yes).trans (k.config d).symm)
  have base : a.calls.timer.base = b.calls.timer.base := by
    rw [← e.located.timer,← d.located.timer,ptr]
  have conn : a.b.conn a.x = b.b.conn b.x := by rw [Buffers.conn,Buffers.conn,ptr,pub.conn]

  have text := (timer_base a).trans (base.trans (timer_base b).symm)
  have sp := h.sp_eq.trans ((congrArg (fun x : Buffers => x.childSP os.profile) ptr).trans k.sp_eq.symm)
  have arg := h.args.1.trans (conn.trans k.args.1.symm)
  have now := h.args.2.trans ((congrArg (fun x : Buffers => x.state + 208) ptr).trans k.args.2.symm)
  exact ⟨config,text,sp,arg,now⟩

end Quic.RecordSent.ARM64
