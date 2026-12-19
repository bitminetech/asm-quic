import Expected.QuicCryptoOutRISCV64ABI
import Expected.QuicCryptoOutMachine

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered

def machine : Machine .linuxRV (Invocation) RAMMachine where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  input := Invocation.x
  children := children
  loaded := Loaded
  memory a := mappedBytesView a.physical
  status s := reg s .x10
  abi := restores

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.CryptoOut.RISCV64
