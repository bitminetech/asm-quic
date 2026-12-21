import Proofs.QuicOnAckARM64TimerLease
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

def timerOS : OS → SetLossTimer.RFC9002.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def timerLoad {os : OS} {a : Invocation os} (u : TimerPlacement a.calls) : SetLossTimer.RFC9002.Registered.Load (timerOS os).profile := by
  cases os <;> exact u.load

theorem timer_base (u : TimerPlacement a.calls) : (timerLoad u).base = u.load.base := by
  cases os <;> rfl

theorem timer_ret (u : TimerPlacement a.calls) : (timerLoad u).ret = u.load.ret := by
  cases os <;> rfl

theorem TimerStart.sp_eq (h : TimerStart a s) : s.sp = (childSP os.profile (buffers a)) := by
  rw [h.sp]

theorem TimerStart.frame_eq (h : TimerStart a s) :
    SetLossTimer.RFC9002.ARM64.frame s = (childSP os.profile (buffers a)) - 80 := by
  unfold SetLossTimer.RFC9002.ARM64.frame
  rw [h.sp_eq]

theorem TimerStart.args (h : TimerStart a s) :
    PTOPeriod.ARM64.ptr s 0 = a.b.connection ∧ PTOPeriod.ARM64.ptr s 1 = a.b.clock :=
  ⟨h.conn,h.now⟩

def timerCall (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) :
    SetLossTimer.RFC9002.ARM64.Invocation (timerOS os) where
  load := timerLoad u
  cpu := s
  lease := by
    rw [h.frame_eq,h.args.1,h.args.2]
    exact timerMemory e

theorem TimerStart.config (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    {m : Bytes} (v : View (buffers a) (bytes s.mem) m) :
    SetLossTimer.RFC9002.ARM64.Invocation.cfg (timerCall h e u) = timers a.b m := by
  change SetLossTimer.RFC9002.inputsAt s.mem.read64 (PTOPeriod.ARM64.ptr s 0) (PTOPeriod.ARM64.ptr s 1) = _
  rw [h.args.1,h.args.2]
  exact timer_values e v

theorem TimerStart.landing (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) :
    s.pc = (timerLoad u).base ∧ PTOPeriod.ARM64.ptr s 30 = (timerLoad u).ret := by
  rw [timer_base,timer_ret]
  exact ⟨h.pc.trans (timer_target e u).1.symm,h.link.trans (timer_target e u).2.symm⟩

theorem TimerStart.layout (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true)) :
    SetLossTimer.RFC9002.Registered.Geometry (timerLoad u) s.sp (PTOPeriod.ARM64.ptr s 0) (PTOPeriod.ARM64.ptr s 1) := by
  rw [h.sp_eq,h.args.1,h.args.2]
  have z := timer_geometry e img
  cases os <;> exact z

theorem TimerStart.binding (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true))
    (im : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding (timerLoad u) s.mem.read8 (fun v => s.mem.canExec v 1 = true) := by
  have z := h.bound e img im
  cases os <;> exact z


end Quic.OnAck.ARM64
