import Proofs.QuicCheckEventX86_64Sites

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


set_option linter.unusedSimpArgs false

structure Passed (c : Call os) (i j : Nat) (s : Cpu) : Prop where
  kept : Kept c s
  running : s.ms = none
  sp : s.regs.rsp = c.d.a.sp-16
  amb : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s
  saved : ∀ r, HeapAlloc.X86_64.preserved r → s.regs.get r = c.s.regs.get r
  direction : s.flags.df = false
  pc : s.rip = c.d.a.entry-48
  data : s.regs.rdi = atByte c.d.a.event i
  dest : s.regs.rsi = c.d.a.output
  link : s.mem.readSize .q s.regs.rsp = atByte c.d.a.entry j+5

variable {i j : Nat}

theorem nestedInside (c : Call os) (off : Nat) :
    ∀ e ∈ addressLog c.d.a off, (c.d.a.callee os.profile).Contains e.1 := by
  have ok (i : Nat) (h : i < 33) : (c.d.a.callee os.profile).Contains (atByte (c.d.a.entry-48) i) :=
    member (r := c.d.a.callee os.profile) (c.d.text _ (by simp)).1 (i := i) (by rw [calleeWidth];exact h)
  intro e he
  simp only [addressLog,CheckAddr.X86_64.fixedTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [atByte] using ok 0 (by decide)
  · exact ok 3 (by decide)
  · exact ok 7 (by decide)
  · exact ok 11 (by decide)
  · exact ok 15 (by decide)
  · exact ok 19 (by decide)
  · exact ok 21 (by decide)
  · exact ok 24 (by decide)
  · exact ok 27 (by decide)
  · exact ok 30 (by decide)
  · exact ok 32 (by decide)

theorem eventPort (c : Call os) (i : Nat) :
    atByte c.d.a.event i + 8 = atByte c.d.a.event (i+8) := by
  simp [atByte,BitVec.ofNat_add,BitVec.add_assoc]

theorem keptField (h : Kept c s) (fit : i+8 ≤ c.d.a.count) :
    s.mem.readSize .q (atByte c.d.a.event i) = field c i := by
  unfold field fields bounded
  rw [if_pos (show i + 8 ≤ (args (model os) c).count from fit)]
  exact h.readN _ 8 (fun j hj => fieldCell c.d fit hj)

end Quic.CheckEvent.X86_64
