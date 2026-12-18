import Proofs.QuicV3ARM64State
import Proofs.QuicVgetARM64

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

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

theorem wordLoad (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem wordStore (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]


def set (s : State) (r : BitVec 5) (v : Address) := (s.writeReg64 (.gpr r) v).advancePC

theorem Live.setReg (h : Live c s vs) {r : BitVec 5} (lo : r.toNat < 18) (v : Address) :
    Live c (set s r v) vs := by
  have ambientEq : ambient (set s r v) = ambient s := by
    have ne : r ≠ 31#5 := by intro eq; subst r; contradiction
    simp [ambient,set,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,ne,Ne.symm ne]
  refine ⟨h.kept,h.written,h.running,h.sp,ambientEq.trans h.vec,?_⟩
  intro a ha hb
  have ne : a ≠ r := by intro eq;subst a;omega
  have nz : r ≠ 31#5 := by intro eq;rw [eq] at lo;exact (by decide : ¬ (31#5).toNat < 18) lo
  simp [nz,set,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,ne,Ne.symm ne]
  exact h.saved a ha hb

theorem start (c : Call os) :
    ∃ t, Route c c.s (blocks c.d.a).enter t ∧ Ready c t [] 3 c.d.a.first := by
  let a := c.d.a
  let q := set c.s 9 (num a.first)
  let u := set q 1 (num a.stop)
  let v := set u 10 3
  have h := initial c
  have pc : c.s.pc = address a.entry 0 := by simp [address,c.pc,a]
  have one : Route c c.s [load a 0 a.bounds 8] q := by
    refine tick (i := 0) (op := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0))
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (c.s.pc,some (reg c.s 1+0,8),none) = _
      simp [c.bounds,c.pc,load,atByte,a]
      exact c.bounds
    · have allowed := c.read a.bounds 8 (.inl ⟨rfl,.inl rfl⟩)
      have b : c.s.readReg64 (.gpr 1)+0 = a.bounds := by simp;exact c.bounds
      rw [wordLoad _ _ _ _ _ (by rw [b];exact allowed),b,c.loaded.first]
      rfl
    · intro x n eq
      change some (a.bounds,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inl rfl⟩
  have hq : Live c q [] := h.setReg (by decide) _
  have pq : q.pc = address a.entry 1 := by change c.s.pc + 4 = _;rw [c.pc];rfl
  have two : Route c q [load a 4 (a.bounds+8) 8] u := by
    have b : q.readReg64 (.gpr 1) = a.bounds := c.bounds
    refine tick (i := 1) (op := .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 8))
      (by decide) pq hq.running hq.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp only [observe,pq,b];rfl
    · have allowed := c.read (a.bounds+8) 8 (.inl ⟨rfl,.inr (.inl rfl)⟩)
      rw [wordLoad _ _ _ _ _ (by rw [b];exact allowed),b]
      change (q.writeReg64 _ (c.s.mem.read64 (c.d.a.bounds+8))).advancePC = _
      rw [c.loaded.stop]
      rfl
    · intro x n eq
      change some (a.bounds+8,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inr (.inl rfl)⟩
  have hu : Live c u [] := hq.setReg (by decide) _
  have pu : u.pc = address a.entry 2 := by change q.pc+4 = _;rw [pq, address,BitVec.add_assoc];rfl
  have three : Route c u [ev a 8] v := by
    refine quiet (i := 2) (op := .moveWide .W64 .MOVZ (.gpr 10) 3 0)
      (by decide) pu hu.running hu.kept rfl rfl ?_
    rfl
  refine ⟨v,(one.append two).append three,⟨⟨hu.setReg (by decide) _,rfl,Nat.le_refl _,c.d.ordered,
    c.packet,rfl,?_,rfl,rfl⟩,?_⟩⟩
  · simpa [Args.slot,atByte] using c.output
  · change u.pc+4 = _
    rw [pu,address,BitVec.add_assoc];rfl

end Quic.V3.ARM64
