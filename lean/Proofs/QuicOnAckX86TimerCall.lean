import Proofs.QuicOnAckX86TimerLease
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

def timerOS : OS → SetLossTimer.RFC9002.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def timerLoad {os : OS} {a : Invocation os} (u : TimerPlacement a.calls) : SetLossTimer.RFC9002.Registered.Load (timerOS os).profile := by
  cases os <;> exact u.load

theorem timer_base (u : TimerPlacement a.calls) : (timerLoad u).base = u.load.base := by
  cases os <;> rfl

theorem timer_ret (u : TimerPlacement a.calls) : (timerLoad u).ret = u.load.ret := by
  cases os <;> rfl

theorem TimerStart.sp_eq (h : TimerStart a s) : s.regs.rsp = (childSP os.profile (buffers a)) := by
  rw [h.sp]

def timerCall (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) :
    SetLossTimer.RFC9002.X86_64.Invocation (timerOS os) where
  load := timerLoad u
  cpu := s
  readable := a.readable
  writable := a.writable
  executable := a.executable
  buffers := by
    rw [h.conn,h.now]
    exact timerLease e.geometry

theorem TimerStart.config (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    {m : Bytes} (v : View (buffers a) (bytes s.mem) m) :
    SetLossTimer.RFC9002.X86_64.originalInputs (timerCall h e u).cpu = timers a.b m := by
  change SetLossTimer.RFC9002.inputsAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi = _
  rw [h.conn,h.now]
  exact timer_values e v

theorem TimerStart.landing (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) :
    s.rip = (timerLoad u).base ∧ s.mem.readSize .q s.regs.rsp = (timerLoad u).ret := by
  rw [timer_base,timer_ret]
  exact ⟨h.pc.trans (timer_target e u).1.symm,h.link.trans (timer_target e u).2.symm⟩

theorem TimerStart.layout (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable) :
    SetLossTimer.RFC9002.Registered.Geometry (timerLoad u) s.regs.rsp s.regs.rdi s.regs.rsi := by
  rw [h.sp_eq,h.conn,h.now]
  have z := timer_geometry e img
  cases os <;> exact z

theorem TimerStart.binding (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable)
    (im : readsImage a.initial.mem.read (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding (timerLoad u) s.mem.read a.executable := by
  have z := h.bound e img im
  cases os <;> exact z


end Quic.OnAck.X86_64
