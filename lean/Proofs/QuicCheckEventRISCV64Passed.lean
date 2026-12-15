import Proofs.QuicCheckEventRISCV64Sites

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


set_option linter.unusedSimpArgs false

structure Passed (c : Call) (i j : Nat) (s : RAMMachine) : Prop where
  kept : Kept c s
  sp : s.regs.get? .x2 = some (c.g.d.a.sp-16)
  lr : wordsAt c s (c.g.d.a.sp-8) = c.g.d.a.ret
  pc : s.regs.get? .PC = some (c.g.d.a.entry-48)
  data : s.regs.get? .x10 = some (atByte c.g.d.a.event i)
  dest : s.regs.get? .x11 = some (c.g.d.a.output)
  link : s.regs.get? .x1 = some (atByte c.g.d.a.entry j+4)

variable {i j : Nat}

theorem nestedInside (c : Call) (off : Nat) :
    ∀ e ∈ addressLog c.g.d.a off, (c.g.d.a.callee .linuxRV).Contains e.1 := by
  have ok (i : Nat) (h : i < 40) : (c.g.d.a.callee .linuxRV).Contains (atByte (c.g.d.a.entry-48) i) :=
    member (r := c.g.d.a.callee .linuxRV) (c.g.d.text _ (by simp)).1 (i := i) (by rw [calleeWidth];exact h)
  intro e he
  simp only [addressLog,CheckAddr.RISCV64.fixedTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [atByte] using ok 0 (by decide)
  · exact ok 4 (by decide)
  · exact ok 8 (by decide)
  · exact ok 12 (by decide)
  · exact ok 16 (by decide)
  · exact ok 20 (by decide)
  · exact ok 24 (by decide)
  · exact ok 28 (by decide)
  · exact ok 32 (by decide)
  · exact ok 36 (by decide)

theorem eventPort (c : Call) (i : Nat) :
    atByte c.g.d.a.event i + 8 = atByte c.g.d.a.event (i+8) := by
  simp [atByte,BitVec.ofNat_add,BitVec.add_assoc]

theorem keptField (h : Kept c s) (fit : i+8 ≤ c.g.d.a.count) :
    wordsAt c s (atByte c.g.d.a.event i) = field c i := by
  unfold field fields bounded
  rw [if_pos (show i + 8 ≤ (args model c).count from fit)]
  change wordsAt c s (atByte c.g.d.a.event i) = wordsAt c c.g.s (atByte c.g.d.a.event i)
  apply Quic.Lookup.RVBody.viewEq
  intro j hj
  simp only [mapping,mappedRead]
  apply Eq.symm
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply h.footprint
  apply c.grants.code c.g.d.a.bytes (by simp)
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member c.g.d.event (i := i+j) (by change i+j < c.g.d.a.count;omega)

end Quic.CheckEvent.RVBody
