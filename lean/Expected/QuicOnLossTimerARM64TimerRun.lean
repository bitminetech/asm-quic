import Expected.QuicSetLossTimerRFCARM64Baseline
import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicSpaceARM64

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

abbrev TimerEvent := SetLossTimer.ARM64.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw (base ret : Address) (s t : State) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.ARM64.advance) (fun v => some v.pc = some ret) s t

def TimerRun (base ret : Address) (s : State) (es : List TimerEvent) (t : State) : Prop :=
  timerRaw base ret s t ∧ SetLossTimer.RFC9002.ARM64.LinkedFetched base s es t

def timerLink (s : State) (ret : Address) : Prop :=
  reg s 30 = ret

end Quic.OnLossTimer.ARM64
