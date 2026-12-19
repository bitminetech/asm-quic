import Expected.QuicOnLossTimerPeriodTrace
import Expected.QuicOnLossTimerX86Platform
import Expected.QuicPTOPeriodUncappedX86_64Baseline
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def periodRaw (base ret : Address) (s t : Cpu) : Prop :=
  ∃ es : List PTOPeriodUncapped.Event,
    PTOPeriodUncapped.X86_64.FetchedFull base s es t ∧
    t.rip = ret ∧ BeforeReturn ret es

end Quic.OnLossTimer.X86_64
