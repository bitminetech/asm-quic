import Expected.QuicV3ARM64State
import Proofs.QuicV3ARM64Memory

namespace Quic.V3.ARM64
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

abbrev width (c : Call os) (i : Nat) := span c.s.mem.read8 c.d.a.packet i
abbrev acc (c : Call os) (i j : Nat) := Vget.accumulator c.s.mem.read8 (c.d.a.byte i) j

structure Live (c : Call os) (s : State) (vs : List Address) : Prop where
  kept : Kept c s
  written : Published c.d.a (s.mem.read64) vs
  running : s.status = .Running
  sp : s.sp = c.s.sp
  vec : ambient s = ambient c.s
  saved : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 31 → s.regs.read i = c.s.regs.read i

structure Loop (c : Call os) (s : State) (vs : List Address) (k i : Nat) : Prop extends Live c s vs where
  len : vs.length + k = 3
  low : c.d.a.first ≤ i
  high : i ≤ c.d.a.stop
  packet : reg s 0 = c.d.a.packet
  stop : reg s 1 = num c.d.a.stop
  output : reg s 2 = c.d.a.slot vs.length
  left : reg s 10 = num k
  pos : reg s 9 = num i

structure Ready (c : Call os) (s : State) (vs : List Address) (k i : Nat) : Prop extends Loop c s vs k i where
  pc : s.pc = atByte c.d.a.entry (if k = 0 then 100 else 12)

structure Copying (c : Call os) (s : State) (vs : List Address) (k i j : Nat) : Prop
    extends Loop c s vs (k+1) (i+(j+1)) where
  pc : s.pc = atByte c.d.a.entry 60
  beginAt : c.d.a.first ≤ i
  fits : i + width c i ≤ c.d.a.stop
  endAt : reg s 4 = num (i+width c i)
  payload : reg s 6 = acc c i j

variable {vs : List Address} {i k j : Nat}

theorem initial (c : Call os) : Live c c.s [] :=
  ⟨MemoryFrame.refl _ _,(by intro i h;cases h),c.live,rfl,rfl,fun _ _ _ => rfl⟩

end Quic.V3.ARM64
