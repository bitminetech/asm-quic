import Expected.QuicDiscardSpaceRISCV64SpaceRun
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



def spaceRaw (s t : RAMMachine) : Prop :=
  (Space.RISCV64.retireSteps 7).run s = .ok true t

end Quic.DiscardSpace.Machine.RISCV64
