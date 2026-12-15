import Proofs.QuicCheckEventARM64Tick
import Proofs.QuicCheckAddrARM64

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


def addressLog (a : Args) (off : Nat) : List Obs :=
  CheckAddr.ARM64.fixedTrace ⟨a.entry-48,atByte a.event off,a.output,a.sp-16,0⟩

def blocks (a : Args) : Blocks where
  start := [save a 0 (a.sp-16) 16, ev a 4]
  test := fun
    | .room => [load a 8 a.room 8, ev a 12, ev a 16]
    | .size => [load a 20 a.event 8, ev a 24, ev a 28]
    | .aligned => [ev a 32, ev a 36]
    | .fits => [ev a 40, ev a 44]
    | .k1 => [load a 48 (a.event+8) 8, ev a 52, ev a 56]
    | .k2 => [ev a 60, ev a 64]
    | .k3 => [ev a 68, ev a 72]
    | .k4 => [ev a 76, ev a 80]
    | .k5 => [ev a 84, ev a 88]
    | .k6 => [ev a 92, ev a 96]
    | .k7 => [ev a 100, ev a 104]
    | .datagram => [ev a 112, ev a 116]
    | .count => [load a 120 (a.event+56) 8, ev a 124, ev a 128, ev a 132]
    | .payload => [ev a 136, ev a 140, ev a 144]
    | .dial => [ev a 164, ev a 168]
    | .peer => [load a 172 (a.event+64) 8, ev a 176, ev a 180]
    | .openSize => [ev a 200, ev a 204]
    | .write => [ev a 212, ev a 216]
    | .length => [load a 220 (a.event+24) 8, ev a 224, ev a 228, ev a 232]
    | .closeSize => [ev a 240, ev a 244]
    | .code => [ev a 252, ev a 256]
    | .badCode => [load a 260 (a.event+24) 8, ev a 264, ev a 268]
  last := fun
    | .unknown => [ev a 108, ev a 280, save a 284 a.output 8, ev a 288, load a 292 (a.sp-16) 16, ev a 296]
    | .addr24 => [ev a 148, ev a 152, ev a 156] ++
        addressLog a 24 ++ [ev a 160, load a 292 (a.sp-16) 16, ev a 296]
    | .addr32 => [ev a 184, ev a 188, ev a 192] ++
        addressLog a 32 ++ [ev a 196, load a 292 (a.sp-16) 16, ev a 296]
    | .opened => [ev a 208, ev a 272, ev a 276, save a 284 a.output 8, ev a 288, load a 292 (a.sp-16) 16, ev a 296]
    | .written => [ev a 236, ev a 272, ev a 276, save a 284 a.output 8, ev a 288, load a 292 (a.sp-16) 16, ev a 296]
    | .closed => [ev a 248, ev a 272, ev a 276, save a 284 a.output 8, ev a 288, load a 292 (a.sp-16) 16, ev a 296]
    | .good => [ev a 272, ev a 276, save a 284 a.output 8, ev a 288, load a 292 (a.sp-16) 16, ev a 296]
    | .bad => [ev a 280, save a 284 a.output 8, ev a 288, load a 292 (a.sp-16) 16, ev a 296]
  startBound := by simp
  testBound := by intro g; cases g <;> simp
  lastBound := by intro e; cases e <;> simp [addressLog,CheckAddr.ARM64.fixedTrace]

end Quic.CheckEvent.ARM64
