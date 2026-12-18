import Expected.QuicPeerStreamRISCV64Engine
import Expected.QuicPeerStreamRISCV64Children
import Expected.QuicPeerStreamRISCV64LookupLease
import Expected.QuicPeerStreamRISCV64CreateLease
import Expected.QuicPeerStreamRISCV64ABI
import Expected.QuicPeerStreamMachine

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered

def machine : Machine .linuxRV (Invocation) RAMMachine where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  children := children
  loaded l a := Loaded l a ∧ LookupLease a ∧ CreateLease a
  memory a := mappedBytesView a.physical
  status s := reg s .x10
  abi := restores
  input a := a.input

def LinuxExpected : Prop := Equal (requirements machine)

end Quic.PeerStream.RISCV64
