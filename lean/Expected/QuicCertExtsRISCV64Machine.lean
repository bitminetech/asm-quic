import Expected.QuicCertExtsRISCV64Engine
import Expected.QuicCertExtsRISCV64ABI
import Expected.QuicCertExtsMachine

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered

def machine : Machine .linuxRV (Invocation) RAMMachine where
  cpu := engine
  initial a := a.initial
  buffers a := a.b
  children a := children a.callee
  loaded l a := Loaded l a
  memory a := mappedBytesView a.physical
  status s := reg s .x10
  abi a := restores a
  input a := a.input

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.CertExts.RISCV64
