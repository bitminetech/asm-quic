import Expected.QuicConfirmRISCV64FreeEnv
import Expected.QuicConfirmSites
import Expected.QuicSpaceRV

noncomputable section

namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered


def FreeRun {l : Load .linuxRV} (d : Children l) (s : RAMMachine) (es : List Event) (t : RAMMachine) : Prop :=
  HeapFree.RISCV64.Steps (d.load Site.tls).actualEntry es s t ∧
    t.regs.get? .PC = some (continuation (d.load Site.tls))

def freeRaw {l : Load .linuxRV} (d : Children l) (s t : RAMMachine) : Prop :=
  ∃ es, FreeRun d s es t

end Quic.Confirm.Machine.RISCV64
