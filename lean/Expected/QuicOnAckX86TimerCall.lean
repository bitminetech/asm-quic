import Expected.QuicOnAckX86TimerView

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {u : TimerPlacement a.calls}

def timerOS : OS → SetLossTimer.RFC9002.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def timerLoad {os : OS} {a : Invocation os} (u : TimerPlacement a.calls) : SetLossTimer.RFC9002.Registered.Load (timerOS os).profile := by
  cases os <;> exact u.load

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

end Quic.OnAck.X86_64
