import Expected.QuicRecordSentMachine
import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentX86TimerControl

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List PTOPeriod.Event}


open Quic.SetLossTimer.RFC9002 (inputsAt readSlots)

theorem timerWords (f g : Address → Address) (conn clock : Address)
    (eq : inputsAt f conn clock = inputsAt g conn clock) :
    ∀ v ∈ clock :: readSlots conn, f v = g v := by
  intro v hit
  simp only [readSlots,SetLossTimer.connectionReadSlots,List.flatMap_cons,
    List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg (fun z => z.recovery.now) eq
  · exact congrArg (fun z => (z.recovery.space .initial).lossTime) eq
  · exact congrArg (fun z => (z.recovery.space .initial).inFlight) eq
  · exact congrArg (fun z => (z.recovery.space .initial).lastSent) eq
  · exact congrArg (fun z => (z.recovery.space .handshake).lossTime) eq
  · exact congrArg (fun z => (z.recovery.space .handshake).inFlight) eq
  · exact congrArg (fun z => (z.recovery.space .handshake).lastSent) eq
  · exact congrArg (fun z => (z.recovery.space .application).lossTime) eq
  · exact congrArg (fun z => (z.recovery.space .application).inFlight) eq
  · exact congrArg (fun z => (z.recovery.space .application).lastSent) eq
  · exact congrArg (fun z => z.recovery.state) eq
  · exact congrArg (fun z => z.recovery.role) eq
  · exact congrArg (fun z => z.recovery.flags) eq
  · exact congrArg (fun z => z.recovery.smooth) eq
  · exact congrArg (fun z => z.recovery.variance) eq
  · exact congrArg (fun z => z.recovery.delay) eq
  · exact congrArg (fun z => z.recovery.backoff) eq
  · exact congrArg (fun z => z.received) eq
  · exact congrArg (fun z => z.transmitted) eq
  · exact congrArg (fun z => z.largestHandshakeAck) eq

def TimerPlan (a : Invocation os) (es : List PTOPeriod.Event) : Prop :=
  ∃ (load : Load os.profile) (s t : Cpu) (h : TimerReady a s) (e : Loaded load a),
    TimerResult h e es t

theorem timer_same {b : Invocation os} {fs : List PTOPeriod.Event}
    (cov : coverage os) (left : TimerPlan a es) (right : TimerPlan b fs)
    (ptr : a.b = b.b) (pub : Public a.x b.x) (yes : a.x.eliciting) : es = fs := by
  obtain ⟨_,s,t,h,e,r⟩ := left
  obtain ⟨_,u,v,k,d,z⟩ := right
  have schedule : SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.X86_64.registered (timerOS os)) :=
    cov.2.2.2.publicControlAndAddresses
  refine schedule (timerCall h e) (timerCall k d) (h.enter_timer e) (k.enter_timer d) ?_
    es fs r.witness.plan z.witness.plan
  have config := (h.config e).trans ((pub.timer yes).trans (k.config d).symm)
  have base : a.calls.timer.base = b.calls.timer.base := by
    rw [← e.located.timer,← d.located.timer,ptr]
  have conn : a.b.conn a.x = b.b.conn b.x := by rw [Buffers.conn,Buffers.conn,ptr,pub.conn]

  have text := (timer_base a).trans (base.trans (timer_base b).symm)
  have sp := h.sp_eq.trans ((congrArg (fun x : Buffers => x.childSP os.profile) ptr).trans k.sp_eq.symm)
  have arg := h.input.trans (conn.trans k.input.symm)
  have now := h.output.trans ((congrArg (fun x : Buffers => x.state + 208) ptr).trans k.output.symm)

  refine ⟨config,text,sp,arg,now,?_⟩
  change inputsAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi =
    inputsAt (u.mem.readSize .q) u.regs.rdi u.regs.rsi at config
  rw [← arg,← now] at config
  exact timerWords _ _ _ _ config

end Quic.RecordSent.X86_64
