import Expected.QuicOnAckARM64TimerLease

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}

variable {u : TimerPlacement a.calls}

def timerOS : OS → SetLossTimer.RFC9002.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def timerLoad {os : OS} {a : Invocation os} (u : TimerPlacement a.calls) : SetLossTimer.RFC9002.Registered.Load (timerOS os).profile := by
  cases os <;> exact u.load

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

end Quic.OnAck.ARM64
