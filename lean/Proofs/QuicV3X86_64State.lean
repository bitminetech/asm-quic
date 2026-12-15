import Proofs.QuicV3X86_64Memory

namespace Quic.V3.X86_64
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


def blocks (a : Args) : Blocks where
  enter := [load a 0 a.bounds 8, load a 3 (a.bounds+8) 8, ev a 7]
  empty := [ev a 13, ev a 16, ev a 99, load a 104 a.sp 8]
  short := fun i => [ev a 13, ev a 16, load a 18 (a.byte i) 1, ev a 23, ev a 26, ev a 29, ev a 35, ev a 38, ev a 41, ev a 44, ev a 47, ev a 99, load a 104 a.sp 8]
  lead := fun i => [ev a 13, ev a 16, load a 18 (a.byte i) 1, ev a 23, ev a 26, ev a 29, ev a 35, ev a 38, ev a 41, ev a 44, ev a 47, ev a 49, ev a 52, ev a 56]
  more := fun i => [ev a 59, ev a 62, ev a 64, load a 68 (a.byte i) 1, ev a 73, ev a 76, ev a 79]
  store := fun j => [ev a 59, ev a 62, putWord a 81 j, ev a 84, ev a 88, ev a 91]
  finish := [putWord a 93 3, ev a 96, load a 98 a.sp 8]
  setupBound := by simp
  failBound := by simp
  shortBound := by intro;simp
  leadBound := by intro;simp
  moreBound := by intro;simp
  storeBound := by intro;simp
  finishBound := by simp

abbrev width (c : Call os) (i : Nat) := span c.s.mem.read c.d.a.packet i
abbrev acc (c : Call os) (i j : Nat) := Vget.accumulator c.s.mem.read (c.d.a.byte i) j

structure Live (c : Call os) (s : Cpu) (vs : List Address) : Prop where
  kept : Kept c s
  written : Published c.d.a (s.mem.readSize .q) vs
  running : s.ms = none
  sp : s.regs.rsp = c.s.regs.rsp
  amb : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s
  saved : ∀ r, HeapAlloc.X86_64.preserved r → s.regs.get r = c.s.regs.get r

structure Loop (c : Call os) (s : Cpu) (vs : List Address) (k i : Nat) : Prop extends Live c s vs where
  len : vs.length + k = 3
  low : c.d.a.first ≤ i
  high : i ≤ c.d.a.stop
  packet : s.regs.rdi = c.d.a.packet
  stop : s.regs.rsi = num c.d.a.stop
  output : s.regs.rdx = c.d.a.slot vs.length
  left : s.regs.r11 = num k
  pos : s.regs.r10 = num i

structure Ready (c : Call os) (s : Cpu) (vs : List Address) (k i : Nat) : Prop extends Loop c s vs k i where
  pc : s.rip = atByte c.d.a.entry (if k = 0 then 93 else 13)

structure Copying (c : Call os) (s : Cpu) (vs : List Address) (k i j : Nat) : Prop
    extends Loop c s vs (k+1) (i+(j+1)) where
  pc : s.rip = atByte c.d.a.entry 59
  beginAt : c.d.a.first ≤ i
  fits : i + width c i ≤ c.d.a.stop
  endAt : s.regs.r8 = num (i+width c i)
  payload : s.regs.r9 = acc c i j

variable {vs : List Address} {i k j : Nat}

theorem initial (c : Call os) : Live c c.s [] :=
  ⟨MemoryFrame.refl _ _,(by intro i h;cases h),c.live,rfl,rfl,fun _ _ => rfl⟩

end Quic.V3.X86_64
