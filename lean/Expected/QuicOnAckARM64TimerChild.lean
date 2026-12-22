import Expected.QuicCloseTimerARM64Suffix
import Expected.QuicOnAckARM64TimerCall
import Expected.QuicPTOPeriodReference
import Expected.QuicPTOPeriodUncappedReference
import Expected.QuicSetLossTimerARM64Bytes
import Expected.QuicSetLossTimerARM64Schedule
import Expected.QuicSetLossTimerRFCARM64AntiSetup
import Expected.QuicSetLossTimerRFCARM64CreditBranch
import Expected.QuicSetLossTimerRFCARM64Determinism
import Expected.QuicSetLossTimerRFCARM64Timing

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}

variable {u : TimerPlacement a.calls}

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (m : Bytes) (es : List TimerEvent) (t : Arm64.State) : Prop where
  run : TimerRun (a.b.child .timer) (resume a.b .timer) s es t
  bound : es.length ≤ 365
  pc : t.pc = resume a.b .timer
  status : PTOPeriod.ARM64.ptr t 0 = 0
  abi : SetLossTimer.RFC9002.ARM64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.ARM64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timers a.b m)).2
  access : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.ARM64.registered (timerOS os)).scheduled (timerCall h e u) es

end Quic.OnAck.ARM64
