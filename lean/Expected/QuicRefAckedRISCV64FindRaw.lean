import Expected.QuicRefAckedRISCV64FindRun
noncomputable section

namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered



def findRaw (a : Invocation) (l : Load .linuxRV) (s t : RAMMachine) : Prop :=
  let x := RefStream.RISCV64.inputFrom (lookupCall a l s) (mapping a s)
  (RefStream.RISCV64.retireSteps (RefStream.RISCV64.steps x.path)).run s = .ok true t

end Quic.RefAcked.RISCV64
