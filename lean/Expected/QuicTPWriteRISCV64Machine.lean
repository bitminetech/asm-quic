import Expected.QuicTPWriteMachine
import Expected.QuicTPWriteRISCV64ABI
import Expected.QuicTPWriteRISCV64Environment

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered

def contracts : Prop := TPInt.RISCV64.RegisteredTarget.LinuxBaseline

def registered : Machine .linuxRV where
  Guest := Guest
  State := RAMMachine
  Log := CallLog
  buffers g := g.call.b
  initial g := g.call.initial
  memory g s := mappedBytesView g.call.physical s
  work g := g.job
  loaded := Admitted
  returned g := First engine .linuxRV g.call.b (children g.call) g.call.initial
  checked g es := Route engine .linuxRV g.call.b (children g.call) es g.call.initial
  count := charge
  status s := s.regs.get? .x10
  abi g := restores g.call
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.TPWrite.RISCV64
