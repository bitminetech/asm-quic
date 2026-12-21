import Proofs.QuicV3RISCV64Memory

noncomputable section
namespace Quic.V3.RVBody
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


def blocks (a : Args) : Blocks where
  enter := [load a 0 a.bounds 8, load a 4 (a.bounds+8) 8, ev a 6]
  empty := [ev a 8, ev a 86, ev a 88]
  short := fun i => [ev a 8, ev a 12, load a 16 (a.byte i) 1, ev a 20, ev a 24, ev a 26, ev a 30, ev a 34, ev a 86, ev a 88]
  lead := fun i => [ev a 8, ev a 12, load a 16 (a.byte i) 1, ev a 20, ev a 24, ev a 26, ev a 30, ev a 34, ev a 38, ev a 40, ev a 44]
  more := fun i => [ev a 46, ev a 50, load a 54 (a.byte i) 1, ev a 58, ev a 60, ev a 64, ev a 66]
  store := fun j => [ev a 46, putWord a 68 j, ev a 70, ev a 72, ev a 74]
  finish := [putWord a 78 3, ev a 82, ev a 84]
  setupBound := by simp
  failBound := by simp
  shortBound := by intro;simp
  leadBound := by intro;simp
  moreBound := by intro;simp
  storeBound := by intro;simp
  finishBound := by simp

abbrev width (c : Call) (i : Nat) := span (mapping c.g c.g.s).byteAt c.g.d.a.packet i
abbrev acc (c : Call) (i j : Nat) := Vget.accumulator (mapping c.g c.g.s).byteAt (c.g.d.a.byte i) j

structure Live (c : Call) (s : RAMMachine) (vs : List Address) : Prop where
  kept : Kept c s
  written : Published c.g.d.a (wordsAt c s) vs

structure Loop (c : Call) (s : RAMMachine) (vs : List Address) (k i : Nat) : Prop extends Live c s vs where
  len : vs.length + k = 3
  low : c.g.d.a.first ≤ i
  high : i ≤ c.g.d.a.stop
  packet : s.regs.get? .x10 = some (c.g.d.a.packet)
  stop : s.regs.get? .x11 = some (num c.g.d.a.stop)
  output : s.regs.get? .x12 = some (c.g.d.a.slot vs.length)
  left : s.regs.get? .x6 = some (num k)
  pos : s.regs.get? .x5 = some (num i)

structure Ready (c : Call) (s : RAMMachine) (vs : List Address) (k i : Nat) : Prop extends Loop c s vs k i where
  pc : s.regs.get? .PC = some (atByte c.g.d.a.entry (if k = 0 then 78 else 8))

structure Copying (c : Call) (s : RAMMachine) (vs : List Address) (k i j : Nat) : Prop
    extends Loop c s vs (k+1) (i+(j+1)) where
  pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 46)
  beginAt : c.g.d.a.first ≤ i
  fits : i + width c i ≤ c.g.d.a.stop
  endAt : s.regs.get? .x14 = some (num (i+width c i))
  payload : s.regs.get? .x15 = some (acc c i j)

variable {vs : List Address} {i k j : Nat}

theorem initial (c : Call) : Live c c.g.s [] :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,.refl _,.refl _⟩,by intro i h;cases h⟩

end Quic.V3.RVBody
