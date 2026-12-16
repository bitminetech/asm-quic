import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceRV

noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered


def FreeRun {l : Load .linuxRV} (d : Children l) (k : BufferKind) (s : RAMMachine) (es : List Event) (t : RAMMachine) : Prop :=
  HeapFree.RISCV64.Steps (d.load k.site).actualEntry es s t ∧
    t.regs.get? .PC = some (continuation (d.load k.site))

def freeRaw {l : Load .linuxRV} (d : Children l) (k : BufferKind) (s t : RAMMachine) : Prop :=
  ∃ es, FreeRun d k s es t

end Quic.DiscardSpace.Machine.RISCV64
