import Expected.QuicV3X86_64State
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
