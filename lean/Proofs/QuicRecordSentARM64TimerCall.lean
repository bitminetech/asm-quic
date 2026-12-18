import Proofs.QuicRecordSentARM64TimerLease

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

theorem timer_base (a : Invocation os) : (timerLoad os a.calls.timer).base = a.calls.timer.base := by
  cases os <;> rfl

theorem timer_ret (a : Invocation os) : (timerLoad os a.calls.timer).ret = a.calls.timer.ret := by
  cases os <;> rfl

theorem TimerReady.sp_eq (h : TimerReady a s) : s.sp = (a.b.childSP os.profile) := by
  rw [h.held.sp]; cases os <;> exact (BitVec.sub_zero _).symm

theorem TimerReady.frame_eq (h : TimerReady a s) :
    SetLossTimer.RFC9002.ARM64.frame s = (a.b.childSP os.profile) - 80 := by
  unfold SetLossTimer.RFC9002.ARM64.frame
  rw [h.sp_eq]

theorem TimerReady.args (h : TimerReady a s) :
    PTOPeriod.ARM64.ptr s 0 = a.b.conn a.x ∧ PTOPeriod.ARM64.ptr s 1 = a.b.state + 208 :=
  ⟨h.input,h.output⟩

def timerCall (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.ARM64.Invocation (timerOS os) where
  load := timerLoad os a.calls.timer
  cpu := s
  lease := by
    rw [h.frame_eq,h.args.1,h.args.2]
    exact timerMemory e

theorem TimerReady.config (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.ARM64.Invocation.cfg (timerCall h e) = a.x.timer := by
  change SetLossTimer.RFC9002.inputsAt s.mem.read64 (PTOPeriod.ARM64.ptr s 0) (PTOPeriod.ARM64.ptr s 1) = _
  rw [h.args.1,h.args.2]
  exact timer_values e.input e.geometry h.held.view _ (fun _ _ f => read_word s.mem _ (f.fit e.geometry))

theorem TimerReady.landing (h : TimerReady a s) (e : Loaded load a) :
    s.pc = (timerLoad os a.calls.timer).base ∧ PTOPeriod.ARM64.ptr s 30 = (timerLoad os a.calls.timer).ret := by
  rw [timer_base,timer_ret]
  refine ⟨h.pc.trans e.located.timer,Eq.trans h.link ?_⟩
  rw [← e.located.resume]
  cases os <;> rfl

end Quic.RecordSent.ARM64
