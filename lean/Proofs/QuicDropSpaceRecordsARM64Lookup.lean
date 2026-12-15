import Proofs.QuicDropSpaceRecordsARM64Record

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem invokeLookup (h : Config c d s) (hr : ring d c.a.q = c.a.r) (hi : i < c.a.r.count)
    (pc : s.pc = addr c.a.b.base 15) (idx : reg s 21 = w i) :
    ∃ t, Route c.a.b s (lookup c.a.b c.a.q) t ∧ Config c d t ∧
      t.pc = addr c.a.b.base 21 ∧ reg t 21 = w i ∧
      t.mem.read64 (fp c.a.b+104) = w (position c.a.r i) := by
  let b := c.a.b
  have text0 := h.mem.permits
  let s16 := (set s 0 (w i)).setPC (addr b.base 16)
  have e15 : Route b s [.fetch (addr b.base 15)] s16 := by
    refine tick (n := 15) (s := s) (i := .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) (by decide) text0.image h.running pc
      (by decide +kernel) rfl ?_
    rw [move,idx]
    exact advanceEq (b := b) (n := 15) pc
  have sp : s16.sp = fp b := h.sp
  have writable : s16.mem.canWrite (s16.sp+96) 8 = true := by
    rw [sp];exact text0.stackWrite _ (c.ws (j := 12) (by decide))
  let s17 := (s16.setMem (s16.mem.write64 (fp b+96) (w i))).setPC (addr b.base 17)
  have e16 : Route b s16 [.fetch (addr b.base 16),.write (fp b+96) 8] s17 := by
    refine unitStep (n := 16) (s := s16) (i := .str .X64 (.gpr 0) (.Offset .sp 96)) (by decide) text0.image h.running rfl
      (by decide +kernel) (by change [Event.fetch s16.pc,.write (s16.sp+96) 8] = _;rw [sp];rfl) (by simp [readHere,writeHere]) ?_
    rw [saveStack s16 0 (show s16.spAligned = true from h.aligned) writable,sp]

    exact advanceEq (b := b) (n := 16) rfl
  have context : Context c d 12 s17.mem := h.mem.push 12 (by decide) (by decide) (w i)
  have text1 := context.permits.image
  let s18 := (set s17 0 (conn b c.a.q)).setPC (addr b.base 18)
  have e17 : Route b s17 [.fetch (addr b.base 17)] s18 := by
    refine tick (n := 17) (s := s17) (i := .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) (by decide) text1 h.running rfl
      (by decide +kernel) rfl ?_
    rw [move,show reg s17 19 = conn b c.a.q from h.x19]
    exact advanceEq (b := b) (n := 17) rfl
  let s19 := (set s18 1 (fp b+96)).setPC (addr b.base 19)
  have e18 : Route b s18 [.fetch (addr b.base 18)] s19 := by
    refine tick (n := 18) (s := s18) (i := .addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by decide) text1 h.running rfl
      (by decide +kernel) rfl ?_
    rw [addImm,show s18.readReg64 .sp = fp b from h.sp]
    exact advanceEq (b := b) (n := 18) rfl
  let s20 := (set s19 2 (fp b+104)).setPC (addr b.base 20)
  have e19 : Route b s19 [.fetch (addr b.base 19)] s20 := by
    refine tick (n := 19) (s := s19) (i := .addSubImm .W64 .ADD (.gpr 2) .sp 104 false) (by decide) text1 h.running rfl
      (by decide +kernel) rfl ?_
    rw [addImm,show s19.readReg64 .sp = fp b from h.sp]
    exact advanceEq (b := b) (n := 19) rfl
  let start := (set s20 30 (addr b.base 21)).setPC (b.base-720)
  have e20 : Route b s20 [.fetch (addr b.base 20)] start :=
    callStep (s := s20) (n := 20) (by decide) text1 h.running rfl nestedBLs.1 (b.base-720)
      (by simp [b,addr,BitVec.sub_eq_add_neg,BitVec.add_assoc])
  have pre : Config c d start := ⟨⟨context,h.sp,h.running,h.fixed,h.x18⟩,h.x19,h.x20,h.x27⟩
  have slot : start.mem.read64 (fp b+96) = w i := Quic.RecordAt.ARM64.read64_write64 _ _ _

  obtain ⟨t,run,res⟩ := lookupReturn pre hr hi rfl rfl rfl rfl slot rfl idx
  exact ⟨t,e15.append (e16.append (e17.append (e18.append (e19.append (e20.append (run)))))),res⟩

end Quic.DropSpaceRecords.ARM64
