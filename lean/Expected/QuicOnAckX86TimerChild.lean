import Expected.QuicCloseTimerX86_64
import Expected.QuicOnAckX86TimerCall
import Expected.QuicPTOPeriodUncappedReference
import Expected.QuicSetLossTimerRFCSelection
import Expected.QuicSetLossTimerRFCX86_64Credit
import Lean.Elab.Tactic.BVDecide

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {u : TimerPlacement a.calls}

structure TimerResult (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls)
    (m : Bytes) (es : List TimerEvent) (t : Cpu) : Prop where
  run : TimerRun (a.b.child .timer) (resume a.b .timer) s es t
  bound : es.length ≤ 370
  pc : t.rip = resume a.b .timer
  status : t.regs.rax = 0
  abi : SetLossTimer.RFC9002.X86_64.Abi (timerCall h e u) t
  output : SetLossTimer.RFC9002.X86_64.Output (timerCall h e u) t
    (SetLossTimer.RFC9002.reference (timers a.b m)).2
  access : (SetLossTimer.RFC9002.X86_64.registered (timerOS os)).permitted (timerCall h e u) es
  plan : (SetLossTimer.RFC9002.X86_64.registered (timerOS os)).scheduled (timerCall h e u) es

end Quic.OnAck.X86_64
