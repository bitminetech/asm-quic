import Proofs.QuicRecordSentX86TimerLease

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

theorem timer_base (a : Invocation os) : (timerLoad os a.calls.timer).base = a.calls.timer.base := by
  cases os <;> rfl

theorem timer_ret (a : Invocation os) : (timerLoad os a.calls.timer).ret = a.calls.timer.ret := by
  cases os <;> rfl

theorem TimerReady.sp_eq (h : TimerReady a s) : s.regs.rsp = (a.b.childSP os.profile) := by
  rw [h.sp];cases os <;> rfl

def timerCall (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.X86_64.Invocation (timerOS os) where
  load := timerLoad os a.calls.timer
  cpu := s
  readable := a.readable
  writable := a.writable
  executable := a.executable
  buffers := by
    rw [h.input,h.output]
    exact timerLease e.input e.geometry

theorem TimerReady.config (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.X86_64.originalInputs (timerCall h e).cpu = a.x.timer := by
  change SetLossTimer.RFC9002.inputsAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi = _
  rw [h.input,h.output]
  exact timer_values e.input e.geometry h.held.view _ (fun _ _ f => read_word s.mem _ (f.fit e.geometry))

theorem TimerReady.landing (h : TimerReady a s) (e : Loaded load a) :
    s.rip = (timerLoad os a.calls.timer).base ∧ s.mem.readSize .q s.regs.rsp = (timerLoad os a.calls.timer).ret := by
  rw [timer_base,timer_ret,h.sp]
  refine ⟨h.pc.trans e.located.timer,Eq.trans h.link ?_⟩
  rw [← e.located.resume]
  cases os <;> rfl

end Quic.RecordSent.X86_64
