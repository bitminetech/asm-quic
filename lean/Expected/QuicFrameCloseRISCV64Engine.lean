import Expected.QuicFrameCloseRISCV64Program
import Expected.QuicFrameCloseExecution

noncomputable section

namespace Quic.FrameClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered

def engine : Engine RAMMachine where
  pc s := s.regs.get? .PC
  instruction base s e u :=
    retire.run s = .ok true u ∧
    ∃ pc, s.regs.get? .PC = some pc ∧ e = observe pc (pc - base).toNat s

end Quic.FrameClose.RISCV64
