import Expected.QuicOnLossTimerPeriodTrace
import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicPTOPeriodUncappedARM64Baseline
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def periodRaw (base ret : Address) (s t : State) : Prop :=
  ∃ es : List PTOPeriodUncapped.Event,
    PTOPeriodUncapped.ARM64.Fetched (PTOPeriodUncapped.ARM64.program base) s es t ∧
    t.pc = ret ∧ BeforeReturn ret es

end Quic.OnLossTimer.ARM64
