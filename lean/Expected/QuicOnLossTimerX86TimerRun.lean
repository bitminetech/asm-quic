import Expected.QuicSetLossTimerRFCX86_64Baseline
import Expected.QuicOnLossTimerX86Platform
import Expected.QuicSpaceX86

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

abbrev TimerEvent := PTOPeriod.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw (base ret : Address) (s t : Cpu) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.X86_64.advance base) (fun v => some v.rip = some ret) s t

def TimerRun (base ret : Address) (s : Cpu) (es : List TimerEvent) (t : Cpu) : Prop :=
  timerRaw base ret s t ∧ SetLossTimer.RFC9002.X86_64.AllFetched base s es t

def timerLink (s : Cpu) (ret : Address) : Prop :=
  s.mem.readSize .q s.regs.rsp = ret

end Quic.OnLossTimer.X86_64
