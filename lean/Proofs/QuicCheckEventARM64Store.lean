import Proofs.QuicCheckEventARM64Return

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

theorem frameRead (s : State) (v : Address) (i : Nat) (hi : i+8 ≤ 16) :
    (s.mem.write64 c.d.a.output v).read64 (atByte (base c) i) = s.mem.read64 (atByte (base c) i) := by
  have f := MemoryFrame.word (allowed := c.d.a.result.Contains) s.mem c.d.a.output v
    (fun j hj => member (r := c.d.a.result) (i := j) c.d.output hj)
  apply f.read64
  intro j hj
  apply c.d.disjoint (c.d.a.stack os.profile) (by simp)
  apply frameStack
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := c.d.a.frame) (frameValid c.d) (i := i+j) (by change i+j < 16;omega)

theorem store (h : Live c s) (pc : s.pc = atByte c.d.a.entry 284) {v : Address} (src : reg s 5 = v) :
    ∃ t, Route c s [save c.d.a 284 c.d.a.output 8,ev c.d.a 288,load c.d.a 292 (c.d.a.sp-16) 16,ev c.d.a 296] t ∧
      Finished (model os) c t v := by
  have ok : CanWrite c.d.a c.d.a.output 8 := .inl ⟨rfl,rfl⟩
  have out : s.readReg64 (.gpr 2) = c.d.a.output := h.output
  have val : s.readReg64 (.gpr 5) = v := src
  have permit : s.mem.canWrite (s.readReg64 (.gpr 2)+0) 8 = true := by
    rw [out,show c.d.a.output+0 = c.d.a.output from BitVec.add_zero _,h.kept.writeable];exact c.write _ _ ok
  let q := (s.setMem (s.mem.write64 c.d.a.output v)).advancePC
  have first : Route c s [save c.d.a 284 c.d.a.output 8] q := by
    refine tick (i := 71) (op := .str .X64 (.gpr 5) (.Offset (.gpr 2) 0))
      (by decide) pc h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_
    · simp [observe,save,out,pc];exact out
    · rw [wordStore _ _ _ _ _ permit,out,val,show c.d.a.output+0 = c.d.a.output from BitVec.add_zero _]
    · intro x n eq;cases eq;exact ok
  have kept : Kept c q := h.kept.trans (MemoryFrame.word _ _ _ (fun j hj =>
    .inl (member (r := c.d.a.result) (i := j) c.d.output hj)))
  let u := set q 0 0
  have pq : q.pc = atByte c.d.a.entry 288 := by change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have second : Route c q [ev c.d.a 288] u := by
    exact quiet (i := 72) (op := .moveWide .W64 .MOVZ (.gpr 0) 0 0)
      (by decide) pq h.running kept rfl rfl rfl
  have ready : Returning c v u := by
    refine ⟨kept,h.running,h.sp,h.vec,?_,?_,?_,rfl,Slot.ARM64.word_roundtrip _ _ _⟩
    · intro i lo hi
      have ne : i ≠ 0#5 := by intro e;subst i;contradiction
      apply Eq.trans _ (h.saved i lo hi)
      simp [u,q,set,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,ne,ne.symm]
    · have e := frameRead (c := c) s v 0 (by decide)
      simp [atByte,base] at e
      exact e.trans h.fp
    · have e := frameRead (c := c) s v 8 (by decide)
      rw [show atByte (base c) 8 = c.d.a.sp-8 by change c.d.a.sp-16+8 = _;bv_omega] at e
      exact e.trans h.lr
  obtain ⟨t,last,done⟩ := exitRun ready (by change q.pc+4 = _;rw [pq,atByte,BitVec.add_assoc];rfl)
  exact ⟨_,first.append (second.append last),done⟩

end Quic.CheckEvent.ARM64
