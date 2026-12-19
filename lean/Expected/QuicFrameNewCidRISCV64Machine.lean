import Expected.QuicFrameNewCidRISCV64Engine
import Expected.QuicFrameNewCidRISCV64ABI
import Expected.QuicFrameNewCidMachine

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered

def machine : Machine .linuxRV (Invocation) RAMMachine where
  cpu := engine
  initial a := a.initial
  buffers a := a.b
  loaded l a := Loaded l a
  memory a := mappedBytesView a.physical
  status s := reg s .x10
  abi a := restores a
  input a := a.input

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.FrameNewCid.RISCV64
