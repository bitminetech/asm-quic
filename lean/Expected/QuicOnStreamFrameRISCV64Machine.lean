import Expected.QuicOnStreamFrameRISCV64Engine
import Expected.QuicOnStreamFrameRISCV64Lease
import Expected.QuicOnStreamFrameRISCV64LimitLease
import Expected.QuicOnStreamFrameRISCV64ABI
import Expected.QuicOnStreamFrameMachine

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered

structure Entry where
  call : Invocation
  owned : Owned call.input

def machine : Machine .linuxRV (Entry) RAMMachine where
  cpu := engine
  initial a := a.call.initial
  buffers a := a.call.b
  children a := children a.call
  loaded l a := Loaded l a.call ∧ Lease a.call ∧ SegmentLease a.call ∧ LimitLease a.call
  memory a := mappedBytesView a.call.physical
  status s := reg s .x10
  abi a := restores a.call
  input a := a.call.input
  owned a := a.owned

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.OnStreamFrame.RISCV64
