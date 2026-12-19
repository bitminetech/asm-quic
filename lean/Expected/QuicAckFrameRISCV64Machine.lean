import Expected.QuicVputRISCV64Baseline
import Expected.QuicAckFrameRISCV64ABI
import Expected.QuicAckFrameMachine
import Expected.QuicAckFrameRISCV64Children

noncomputable section
namespace Quic.AckFrame.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered

def contracts : Prop := Vput.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  State := RAMMachine
  Log := CallLog
  buffers g := g.call.b
  initial g := g.call.initial
  memory g s := mappedBytesView g.call.physical s
  work g := g.job
  loaded := Admitted
  returned g := First engine .linuxRV g.call.b (children g.call g.env) g.call.initial
  checked g es := Route engine .linuxRV g.call.b (children g.call g.env) es g.call.initial
  count := charge
  status s := s.regs.get? .x10
  abi g := restores g.call
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.AckFrame.RISCV64
