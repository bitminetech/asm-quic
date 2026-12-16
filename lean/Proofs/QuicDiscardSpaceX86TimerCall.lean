import Proofs.QuicDiscardSpaceX86TimerLease
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {u : TimerPlacement d}

def timerOS : OS → SetLossTimer.RFC9002.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def timerLoad {os : OS} {l : Load os.profile} {d : Children l} (u : TimerPlacement d) : SetLossTimer.RFC9002.Registered.Load (timerOS os).profile := by
  cases os <;> exact u.load

theorem timer_base (u : TimerPlacement d) : (timerLoad u).base = u.load.base := by
  cases os <;> rfl

theorem timer_ret (u : TimerPlacement d) : (timerLoad u).ret = u.load.ret := by
  cases os <;> rfl

theorem TimerStart.sp_eq (h : TimerStart a s) : s.regs.rsp = ((buffers a).childSP os.profile) := by
  rw [h.sp];cases os <;> rfl

def timerCall (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d) :
    SetLossTimer.RFC9002.X86_64.Invocation (timerOS os) where
  load := timerLoad u
  cpu := s
  readable := a.readable
  writable := a.writable
  executable := a.executable
  buffers := by
    rw [h.conn,h.now]
    exact timerLease a.input e.geometry

theorem TimerStart.config (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    {m : Bytes} (v : View (buffers a) (arena a s) m) :
    SetLossTimer.RFC9002.X86_64.originalInputs (timerCall h e u).cpu = timerInput m (connIndex (bytes a.initial.mem) (buffers a)) := by
  change SetLossTimer.RFC9002.inputsAt (s.mem.readSize .q) s.regs.rdi s.regs.rsi = _
  rw [h.conn,h.now]
  exact timer_values e v

theorem TimerStart.landing (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d) :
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

end Quic.DiscardSpace.Machine.X86_64
