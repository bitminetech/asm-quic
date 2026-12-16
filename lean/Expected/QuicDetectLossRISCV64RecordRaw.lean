import Expected.QuicDetectLossRISCV64RecordRun
noncomputable section

namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered



def recordRaw (s t : RAMMachine) : Prop :=
  (RecordAt.RISCV64.retireSteps 15).run s = .ok true t

end Quic.DetectLoss.Machine.RISCV64
