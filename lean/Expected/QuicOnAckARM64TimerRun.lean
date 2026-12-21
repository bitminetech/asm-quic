import Expected.QuicSetLossTimerRFCARM64Baseline
import Expected.QuicOnAckARM64Platform
import Expected.QuicSpaceARM64

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered

abbrev TimerEvent := SetLossTimer.ARM64.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw (base ret : Address) (s t : Arm64.State) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.ARM64.advance) (fun v => some v.pc = some ret) s t

def TimerRun (base ret : Address) (s : Arm64.State) (es : List TimerEvent) (t : Arm64.State) : Prop :=
  timerRaw base ret s t ∧ SetLossTimer.RFC9002.ARM64.LinkedFetched base s es t

def timerLink (s : Arm64.State) (ret : Address) : Prop :=
  reg s 30 = ret

end Quic.OnAck.ARM64
