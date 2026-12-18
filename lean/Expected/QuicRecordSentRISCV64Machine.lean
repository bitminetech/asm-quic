import Expected.QuicRecordSentRISCV64Platform
import Expected.QuicRecordSentMachine

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered

def machine : Machine .linuxRV (Invocation) RAMMachine where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  input := Invocation.x
  children := children
  loaded := Loaded
  memory a := mappedBytesView a.physical
  status s := reg s .x10
  abi a r := r.regs.get? .PC = some (a.b.ret) ∧
    (∀ j, ¬ volatileReg j → a.initial.regs.get? j = r.regs.get? j) ∧
    (∀ i, a.footprint i → a.initial.mem[i]? = r.mem[i]?) ∧ RetainsRAM a.initial r

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.RecordSent.RISCV64
