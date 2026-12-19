import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicCryptoUnackedRISCV64Baseline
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

open Quic.RISCV64.WordRAM

def unackedRaw (_base ret : Address) (s t : RAMMachine) : Prop :=
  ∃ es : List CryptoUnacked.Access, CryptoUnacked.RISCV64.Executes es s t ∧
    t.regs.get? .PC = some ret ∧ ∀ e ∈ es, e.pc ≠ ret

end Quic.OnLossTimer.RISCV64
