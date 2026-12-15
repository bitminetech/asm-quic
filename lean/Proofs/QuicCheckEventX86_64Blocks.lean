import Proofs.QuicCheckEventX86_64Tick
import Proofs.QuicCheckAddrX86_64

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


def addressLog (a : Args) (off : Nat) : List Obs :=
  CheckAddr.X86_64.fixedTrace ⟨a.entry-48,atByte a.event off,a.output,a.sp-16,0⟩

def blocks (a : Args) : Blocks where
  start := [ev a 0]
  test := fun
    | .room => [load a 4 a.room 8, ev a 7, ev a 11]
    | .size => [load a 17 a.event 8, ev a 20, ev a 24]
    | .aligned => [ev a 30, ev a 37]
    | .fits => [ev a 43, ev a 46]
    | .k1 => [load a 52 (a.event+8) 8, ev a 56, ev a 60]
    | .k2 => [ev a 62, ev a 66]
    | .k3 => [ev a 68, ev a 72]
    | .k4 => [ev a 74, ev a 78]
    | .k5 => [ev a 80, ev a 84]
    | .k6 => [ev a 86, ev a 90]
    | .k7 => [ev a 92, ev a 96]
    | .datagram => [ev a 103, ev a 107]
    | .count => [load a 109 (a.event+56) 8, ev a 113, ev a 119]
    | .payload => [ev a 121, ev a 125, ev a 128]
    | .dial => [ev a 144, ev a 148]
    | .peer => [load a 150 (a.event+64) 8, ev a 154, ev a 158]
    | .openSize => [ev a 174, ev a 178]
    | .write => [ev a 182, ev a 186]
    | .length => [load a 188 (a.event+24) 8, ev a 192, ev a 196, ev a 199]
    | .closeSize => [ev a 203, ev a 207]
    | .code => [ev a 211, ev a 215]
    | .badCode => [load a 217 (a.event+24) 8, ev a 221, ev a 225]
  last := fun
    | .unknown => [ev a 98, ev a 234, save a 236 a.output 8, ev a 239, ev a 241, load a 245 a.sp 8]
    | .addr24 => [ev a 130, ev a 134, save a 137 (a.sp-16) 8] ++
        addressLog a 24 ++ [ev a 142, ev a 241, load a 245 a.sp 8]
    | .addr32 => [ev a 160, ev a 164, save a 167 (a.sp-16) 8] ++
        addressLog a 32 ++ [ev a 172, ev a 241, load a 245 a.sp 8]
    | .opened => [ev a 180, ev a 227, ev a 232, save a 236 a.output 8, ev a 239, ev a 241, load a 245 a.sp 8]
    | .written => [ev a 201, ev a 227, ev a 232, save a 236 a.output 8, ev a 239, ev a 241, load a 245 a.sp 8]
    | .closed => [ev a 209, ev a 227, ev a 232, save a 236 a.output 8, ev a 239, ev a 241, load a 245 a.sp 8]
    | .good => [ev a 227, ev a 232, save a 236 a.output 8, ev a 239, ev a 241, load a 245 a.sp 8]
    | .bad => [ev a 234, save a 236 a.output 8, ev a 239, ev a 241, load a 245 a.sp 8]
  startBound := by simp
  testBound := by intro g; cases g <;> simp
  lastBound := by intro e; cases e <;> simp [addressLog,CheckAddr.X86_64.fixedTrace]

end Quic.CheckEvent.X86_64
