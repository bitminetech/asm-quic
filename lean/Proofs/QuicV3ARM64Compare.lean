import Proofs.QuicV3ARM64Start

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

open Quic.Vget.ARM64 (compareFlags compareCarry)
def tested (s : State) (x y : Address) := (s.setPState (compareFlags x y)).advancePC
def checked (s : State) (x y pc : Address) := (tested s x y).setPC pc

theorem Live.checkedAt (h : Live c s vs) (x y pc : Address) : Live c (checked s x y pc) vs :=
  ⟨h.kept,h.written,h.running,h.sp,h.vec,h.saved⟩

theorem compare (base : Address) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      tested s (reg s a) (reg s b) := by
  simp [tested,reg,Program.evalInst, execInstWithSvc, shift64, evalAddSub, State.writeReg, State.writeReg64,
    RegFile.write, compareFlags, shiftVal, State.readReg]

theorem cursorTest (h : Live c s vs) (pc : s.pc = atByte c.d.a.entry 12)
    {x y : Address} (left : reg s 9 = x) (right : reg s 1 = y) :
    Route c s [ev c.d.a 12,ev c.d.a 16]
      (checked s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 112 else 20))) := by
  have one : Route c s [ev c.d.a 12] (tested s x y) := by
    refine quiet (i := 3) (op := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,left,right]
  have pq : (tested s x y).pc = atByte c.d.a.entry 16 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 16])
  refine quiet (i := 4) (op := .bCond .CS 96) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = compareFlags x y := rfl
  by_cases ok : y.toNat ≤ x.toNat
  · simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,compareCarry,ok,checked,pq,
      atByte,BitVec.add_assoc]
  · simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,compareCarry,ok,checked,pq,
      State.advancePC,State.setPC,atByte,BitVec.add_assoc]

theorem roomTest (h : Live c s vs) (pc : s.pc = atByte c.d.a.entry 40)
    {x y : Address} (left : reg s 5 = x) (right : reg s 4 = y) :
    Route c s [ev c.d.a 40,ev c.d.a 44]
      (checked s x y (atByte c.d.a.entry (if x.toNat < y.toNat then 112 else 48))) := by
  have one : Route c s [ev c.d.a 40] (tested s x y) := by
    refine quiet (i := 10) (op := .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,left,right]
  have pq : (tested s x y).pc = atByte c.d.a.entry 44 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 44])
  refine quiet (i := 11) (op := .bCond .CC 68) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = compareFlags x y := rfl
  by_cases ok : x.toNat < y.toNat
  · simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,compareCarry,ok,checked,pq,
      atByte,BitVec.add_assoc, Nat.not_le.mpr ok]
  · simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,compareCarry,ok,checked,pq,
      State.advancePC,State.setPC,atByte,BitVec.add_assoc, Nat.le_of_not_lt ok]

theorem innerTest (h : Live c s vs) (pc : s.pc = atByte c.d.a.entry 60)
    {x y : Address} (left : reg s 9 = x) (right : reg s 4 = y) :
    Route c s [ev c.d.a 60,ev c.d.a 64]
      (checked s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 84 else 68))) := by
  have one : Route c s [ev c.d.a 60] (tested s x y) := by
    refine quiet (i := 15) (op := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 4) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,left,right]
  have pq : (tested s x y).pc = atByte c.d.a.entry 64 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 64])
  refine quiet (i := 16) (op := .bCond .CS 20) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = compareFlags x y := rfl
  by_cases ok : y.toNat ≤ x.toNat
  · simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,compareCarry,ok,checked,pq,
      atByte,BitVec.add_assoc]
  · simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,compareCarry,ok,checked,pq,
      State.advancePC,State.setPC,atByte,BitVec.add_assoc]

end Quic.V3.ARM64
