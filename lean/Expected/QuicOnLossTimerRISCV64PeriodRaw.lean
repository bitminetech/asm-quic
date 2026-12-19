import Expected.QuicOnLossTimerPeriodTrace
import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicPTOPeriodUncappedRISCV64Baseline
noncomputable section

namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered

def periodRaw (base ret : Address) (s t : RAMMachine) : Prop :=
  ∃ es : List PTOPeriodUncapped.Event,
    PTOPeriodUncapped.RISCV64.FetchedFull base s es t ∧
    t.regs.get? .PC = some ret ∧ BeforeReturn ret es

end Quic.OnLossTimer.RISCV64
