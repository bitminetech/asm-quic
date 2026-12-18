import Expected.QuicOnMaxStreamDataRISCV64Platform

noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered

def restores (a : Invocation) (r : RAMMachine) : Prop :=
    r.regs.get? .PC = some (a.b.ret) ∧
    (∀ j, ¬ volatileReg j → a.initial.regs.get? j = r.regs.get? j) ∧
    (∀ i, a.footprint i → a.initial.mem[i]? = r.mem[i]?) ∧ RetainsRAM a.initial r
end Quic.OnMaxStreamData.RISCV64
