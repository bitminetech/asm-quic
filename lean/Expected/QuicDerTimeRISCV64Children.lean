import Expected.QuicDerDigitsRISCV64Baseline
import Expected.QuicDerTimeRISCV64Engine

noncomputable section
namespace Quic.DerTime.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered

open Quic.DerDigits.RISCV64
open Quic.RISCV64.WordRAM

def children (l : Load .linuxRV) : Children RAMMachine where
  run _ s t := ∃ es, Executes es s t ∧ t.regs.get? .PC = some (DerDigits.callReturn l) ∧
    ∀ e ∈ es, e.pc ≠ DerDigits.callReturn l
  witness _ s t obs := ∃ (g : Guest) (es : List DerDigits.Access), obs = .digits es ∧ g.machine = s ∧ Loaded l g ∧
    registered.run l g es {g with machine := t} ∧ Equal (DerDigits.requirements registered)

end Quic.DerTime.RISCV64
