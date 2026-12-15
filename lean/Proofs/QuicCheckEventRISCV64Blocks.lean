import Proofs.QuicCheckEventRISCV64Tick
import Proofs.QuicCheckAddrRISCV64

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


def addressLog (a : Args) (off : Nat) : List Obs :=
  CheckAddr.RISCV64.fixedTrace ⟨a.entry-48,atByte a.event off,a.output,a.sp-16,0⟩

def blocks (a : Args) : Blocks where
  start := [ev a 0, save a 2 (a.sp-8) 8]
  test := fun
    | .room => [load a 4 a.room 8, ev a 8, ev a 10]
    | .size => [load a 14 a.event 8, ev a 18]
    | .aligned => [ev a 22, ev a 26]
    | .fits => [ev a 30]
    | .k1 => [load a 34 (a.event+8) 8, ev a 38, ev a 40]
    | .k2 => [ev a 44, ev a 46]
    | .k3 => [ev a 50, ev a 52]
    | .k4 => [ev a 56, ev a 58]
    | .k5 => [ev a 62, ev a 64]
    | .k6 => [ev a 68, ev a 70]
    | .k7 => [ev a 74, ev a 76]
    | .datagram => [ev a 82, ev a 86]
    | .count => [load a 90 (a.event+56) 8, ev a 94, ev a 96]
    | .payload => [ev a 100, ev a 104]
    | .dial => [ev a 118, ev a 122]
    | .peer => [load a 126 (a.event+64) 8, ev a 130, ev a 134]
    | .openSize => [ev a 150, ev a 154]
    | .write => [ev a 160, ev a 164]
    | .length => [load a 168 (a.event+24) 8, ev a 172, ev a 176]
    | .closeSize => [ev a 182, ev a 184]
    | .code => [ev a 190, ev a 194]
    | .badCode => [load a 198 (a.event+24) 8, ev a 202, ev a 206]
  last := fun
    | .unknown => [ev a 80, ev a 214, save a 216 a.output 8, ev a 220, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .addr24 => [ev a 108, ev a 110, ev a 112] ++
        addressLog a 24 ++ [ev a 116, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .addr32 => [ev a 138, ev a 142, ev a 144] ++
        addressLog a 32 ++ [ev a 148, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .opened => [ev a 158, ev a 210, ev a 212, save a 216 a.output 8, ev a 220, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .written => [ev a 180, ev a 210, ev a 212, save a 216 a.output 8, ev a 220, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .closed => [ev a 188, ev a 210, ev a 212, save a 216 a.output 8, ev a 220, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .good => [ev a 210, ev a 212, save a 216 a.output 8, ev a 220, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
    | .bad => [ev a 214, save a 216 a.output 8, ev a 220, load a 222 (a.sp-8) 8, ev a 224, ev a 226]
  startBound := by simp
  testBound := by intro g; cases g <;> simp
  lastBound := by intro e; cases e <;> simp [addressLog,CheckAddr.RISCV64.fixedTrace]

end Quic.CheckEvent.RVBody
