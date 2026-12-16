import Expected.QuicSetLossTimerRFCX86_64Baseline
import Expected.QuicDiscardSpaceX86Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

abbrev TimerEvent := PTOPeriod.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw {os : OS} {l : Load os.profile} (d : Children l) (s t : Cpu) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.X86_64.advance (d.load .timer).actualEntry) (fun v => some v.rip = some (continuation (d.load .timer))) s t

def TimerRun {os : OS} {l : Load os.profile} (d : Children l) (s : Cpu) (es : List TimerEvent) (t : Cpu) : Prop :=
  timerRaw d s t ∧ SetLossTimer.RFC9002.X86_64.AllFetched (d.load .timer).actualEntry s es t

end Quic.DiscardSpace.Machine.X86_64
