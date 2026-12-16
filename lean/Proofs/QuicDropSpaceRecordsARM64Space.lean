import Proofs.QuicSetLossTimerARM64Space
import Proofs.QuicDropSpaceRecordsARM64Record

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

open Quic.SetLossTimer.ARM64 (SpaceCoreEntry spaceTrace)
open Quic.Space.Registered (result validIndex)

theorem spaceValue {n : Nat} (small : n < 3) : result (w n) = w (spaceOffset n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem returnSpace (h : Config c d s) (pc : s.pc = c.a.b.base-2816)
    (x : reg s 0 = fp c.a.b+96) (y : reg s 1 = fp c.a.b+104)
    (slot : s.mem.read64 (fp c.a.b+96) = w c.a.q.space) (lr : reg s 30 = addr c.a.b.base 46) :
    ∃ t, Route c.a.b s ((spaceTrace (c.a.b.base-2816) s).map Event.nested) t ∧
      Config c d t ∧ t.pc = addr c.a.b.base 46 ∧
      t.mem.read64 (fp c.a.b+104) = w (spaceOffset c.a.q.space) := by
  let base := c.a.b.base-2816
  have value : Quic.Space.ARM64.input s = w c.a.q.space := by
    change s.mem.read64 (reg s 0) = _
    rw [x,slot]
  have small := c.valid.layout.spaceBound
  have fit : Fits (stack c.a.b) (fp c.a.b+104) 8 := c.ws (j := 13) (by decide)
  have entry : SpaceCoreEntry base s := by
    refine ⟨h.running,h.mem.permits.space,pc,?_,?_,?_,?_⟩
    · rw [value,validIndex,wn (by omega)];exact small
    · change s.mem.canRead (reg s 0) 8 = true
      rw [x];exact h.mem.permits.stackRead _ (c.ws (j := 12) (by decide))
    · change s.mem.canWrite (reg s 1) 8 = true
      rw [y];exact h.mem.permits.stackWrite _ fit
    · change Apart base 28 (reg s 1) 8
      rw [y];exact c.textApart (.inr fit) (spaceText c.a.b) (by simp [Text])
  obtain ⟨t,run,mem,ret,sp,live,_,regs,amb,raw⟩ := Quic.SetLossTimer.SpaceARM64.core_registers base s entry
  have fixed : ambient t = ambient s :=
    congrArg (fun a : State => {a with sp := 0, status := .Running, pstate := PState.zero}) amb
  change t.mem = s.mem.write64 (reg s 1) (result (Quic.Space.ARM64.input s)) at mem
  rw [y,value,spaceValue small] at mem
  refine ⟨t,.space entry x y h.sp lr run ret,⟨⟨?_,sp.trans h.sp,live,fixed.trans h.fixed,
    ⟨(regs 18 (by decide) (by decide)).trans h.x18.1,
     raw.trans h.x18.2⟩⟩,(regs 19 (by decide) (by decide)).trans h.x19,
    (regs 20 (by decide) (by decide)).trans h.x20,(regs 27 (by decide) (by decide)).trans h.x27⟩,
    ret.trans lr,?_⟩
  · rw [mem];exact h.mem.push 13 (by decide) (by decide) _
  · rw [mem];exact Quic.RecordAt.ARM64.read64_write64 _ _ _

theorem invokeSpace (h : Config c d s) (pc : s.pc = addr c.a.b.base 41) :
    ∃ t, Route c.a.b s (spaceEvents c.a.b) t ∧ Config c d t ∧
      t.pc = addr c.a.b.base 46 ∧ t.mem.read64 (fp c.a.b+104) = w (spaceOffset c.a.q.space) := by
  let b := c.a.b
  have text0 := h.mem.permits
  let s42 := (set s 1 (w c.a.q.space)).setPC (addr b.base 42)
  have e41 : Route b s [.fetch (addr b.base 41)] s42 := by
    refine tick (n := 41) (s := s) (i := .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) (by decide) text0.image h.running pc
      (by decide +kernel) rfl ?_
    rw [move,h.x20]
    exact advanceEq (b := b) (n := 41) pc
  have sp : s42.sp = fp b := h.sp
  have writable : s42.mem.canWrite (s42.sp+96) 8 = true := by
    rw [sp];exact text0.stackWrite _ (c.ws (j := 12) (by decide))
  let s43 := (s42.setMem (s42.mem.write64 (fp b+96) (w c.a.q.space))).setPC (addr b.base 43)
  have e42 : Route b s42 [.fetch (addr b.base 42),.write (fp b+96) 8] s43 := by
    refine unitStep (n := 42) (s := s42) (i := .str .X64 (.gpr 1) (.Offset .sp 96)) (by decide) text0.image h.running rfl
      (by decide +kernel) (by change [Event.fetch s42.pc,.write (s42.sp+96) 8] = _;rw [sp];rfl) (by simp [readHere,writeHere]) ?_
    rw [saveStack s42 1 (show s42.spAligned = true from h.aligned) writable,sp]

    exact advanceEq (b := b) (n := 42) rfl
  have context : Context c d 12 s43.mem := h.mem.push 12 (by decide) (by decide) (w c.a.q.space)
  have text1 := context.permits.image
  let s44 := (set s43 0 (fp b+96)).setPC (addr b.base 44)
  have e43 : Route b s43 [.fetch (addr b.base 43)] s44 := by
    refine tick (n := 43) (s := s43) (i := .addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by decide) text1 h.running rfl
      (by decide +kernel) rfl ?_
    rw [addImm,show s43.readReg64 .sp = fp b from h.sp]
    exact advanceEq (b := b) (n := 43) rfl
  let s45 := (set s44 1 (fp b+104)).setPC (addr b.base 45)
  have e44 : Route b s44 [.fetch (addr b.base 44)] s45 := by
    refine tick (n := 44) (s := s44) (i := .addSubImm .W64 .ADD (.gpr 1) .sp 104 false) (by decide) text1 h.running rfl
      (by decide +kernel) rfl ?_
    rw [addImm,show s44.readReg64 .sp = fp b from h.sp]
    exact advanceEq (b := b) (n := 44) rfl
  let start := (set s45 30 (addr b.base 46)).setPC (b.base-2816)
  have e45 : Route b s45 [.fetch (addr b.base 45)] start :=
    callStep (s := s45) (n := 45) (by decide) text1 h.running rfl nestedBLs.2.1 (b.base-2816)
      (by simp [b,addr,BitVec.sub_eq_add_neg,BitVec.add_assoc])
  have pre : Config c d start := ⟨⟨context,h.sp,h.running,h.fixed,h.x18⟩,h.x19,h.x20,h.x27⟩
  have slot : start.mem.read64 (fp b+96) = w c.a.q.space := Quic.RecordAt.ARM64.read64_write64 _ _ _

  obtain ⟨t,run,res⟩ := returnSpace pre rfl rfl rfl slot rfl
  exact ⟨t,e41.append (e42.append (e43.append (e44.append (e45.append (run))))),res⟩

end Quic.DropSpaceRecords.ARM64
