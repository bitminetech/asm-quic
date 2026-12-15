import Proofs.QuicCheckEventARM64Sites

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


set_option linter.unusedSimpArgs false

structure Passed (c : Call os) (i j : Nat) (s : State) : Prop where
  kept : Kept c s
  running : s.status = .Running
  sp : s.sp = c.d.a.sp-16
  vec : s.vregs = c.s.vregs
  saved : ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 29 → s.regs.read i = c.s.regs.read i
  fp : s.mem.read64 (c.d.a.sp-16) = reg c.s 29
  lr : s.mem.read64 (c.d.a.sp-8) = c.d.a.ret
  pc : s.pc = c.d.a.entry-48
  data : s.readReg64 .x0 = atByte c.d.a.event i
  dest : s.readReg64 .x1 = c.d.a.output
  link : s.readReg64 .lr = atByte c.d.a.entry j+4

variable {i j : Nat}

theorem nestedInside (c : Call os) (off : Nat) :
    ∀ e ∈ addressLog c.d.a off, (c.d.a.callee os.profile).Contains e.1 := by
  have ok (i : Nat) (h : i < 40) : (c.d.a.callee os.profile).Contains (atByte (c.d.a.entry-48) i) :=
    member (r := c.d.a.callee os.profile) (c.d.text _ (by simp)).1 (i := i) (by rw [calleeWidth];exact h)
  intro e he
  simp only [addressLog,CheckAddr.ARM64.fixedTrace,List.mem_cons,List.not_mem_nil,or_false] at he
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

theorem eventPort (c : Call os) (i : Nat) :
    atByte c.d.a.event i + 8 = atByte c.d.a.event (i+8) := by
  simp [atByte,BitVec.ofNat_add,BitVec.add_assoc]

theorem keptField (h : Kept c s) (fit : i+8 ≤ c.d.a.count) :
    s.mem.read64 (atByte c.d.a.event i) = field c i := by
  unfold field fields bounded
  rw [if_pos (show i + 8 ≤ (args (model os) c).count from fit)]
  exact h.read64 _ (fun j hj => fieldCell c.d fit hj)

end Quic.CheckEvent.ARM64
