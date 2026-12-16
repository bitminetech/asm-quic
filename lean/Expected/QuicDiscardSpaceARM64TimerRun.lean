import Expected.QuicSetLossTimerRFCARM64Baseline
import Expected.QuicDiscardSpaceARM64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceARM64

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

abbrev TimerEvent := SetLossTimer.ARM64.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw {os : OS} {l : Load os.profile} (d : Children l) (s t : State) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.ARM64.advance) (fun v => some v.pc = some (continuation (d.load .timer))) s t

def TimerRun {os : OS} {l : Load os.profile} (d : Children l) (s : State) (es : List TimerEvent) (t : State) : Prop :=
  timerRaw d s t ∧ SetLossTimer.RFC9002.ARM64.LinkedFetched (d.load .timer).actualEntry s es t

end Quic.DiscardSpace.Machine.ARM64
