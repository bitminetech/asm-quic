import Expected.QuicOnResetStreamRISCV64Engine
import Expected.QuicOnResetStreamRISCV64Lease
import Expected.QuicOnResetStreamRISCV64LimitLease
import Expected.QuicOnResetStreamRISCV64ABI
import Expected.QuicOnResetStreamMachine

noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered

structure Entry where
  call : Invocation
  owned : Owned call.input

def machine : Machine .linuxRV (Entry) RAMMachine where
  cpu := engine
  initial a := a.call.initial
  buffers a := a.call.b
  children a := children a.call
  loaded l a := Loaded l a.call ∧ Lease a.call ∧ DropLease a.call ∧ LimitLease a.call
  memory a := mappedBytesView a.call.physical
  status s := reg s .x10
  abi a := restores a.call
  input a := a.call.input
  owned a := a.owned

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.OnResetStream.RISCV64
