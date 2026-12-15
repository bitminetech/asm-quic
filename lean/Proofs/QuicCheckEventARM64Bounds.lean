import Proofs.QuicCheckEventARM64Front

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
open Quic.Vget.ARM64 (compareFlags compareCarry)
theorem cmp40 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 40) {x y : Address} (lhs : reg s 4 = x) (rhs : reg s 3 = y) :
    Route c s [ev c.d.a 40,ev c.d.a 44]
      (checked s x y (atByte c.d.a.entry (if x.toNat ≤ y.toNat then 48 else 280))) := by
  have one : Route c s [ev c.d.a 40] (tested s x y) := by
    refine quiet (i := 10) (op := .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,lhs,rhs]
  have pq : (tested s x y).pc = atByte c.d.a.entry 44 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 44])
  refine quiet (i := 11) (op := .bCond .HI 236) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = Quic.Vget.ARM64.compareFlags x y := rfl
  by_cases ok : x.toNat ≤ y.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp128 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 128) {x y : Address} (lhs : reg s 5 = x) (rhs : reg s 6 = y) :
    Route c s [ev c.d.a 128,ev c.d.a 132]
      (checked s x y (atByte c.d.a.entry (if x.toNat < y.toNat then 136 else 280))) := by
  have one : Route c s [ev c.d.a 128] (tested s x y) := by
    refine quiet (i := 32) (op := .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,lhs,rhs]
  have pq : (tested s x y).pc = atByte c.d.a.entry 132 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 132])
  refine quiet (i := 33) (op := .bCond .CS 148) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = Quic.Vget.ARM64.compareFlags x y := rfl
  by_cases ok : x.toNat < y.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp228 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 228) {x y : Address} (lhs : reg s 5 = x) (rhs : reg s 6 = y) :
    Route c s [ev c.d.a 228,ev c.d.a 232]
      (checked s x y (atByte c.d.a.entry (if x.toNat ≤ y.toNat then 236 else 280))) := by
  have one : Route c s [ev c.d.a 228] (tested s x y) := by
    refine quiet (i := 57) (op := .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,lhs,rhs]
  have pq : (tested s x y).pc = atByte c.d.a.entry 232 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 232])
  refine quiet (i := 58) (op := .bCond .HI 48) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = Quic.Vget.ARM64.compareFlags x y := rfl
  by_cases ok : x.toNat ≤ y.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp140 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 140) {x y : Address} (lhs : reg s 5 = x) (rhs : reg s 4 = y) :
    Route c s [ev c.d.a 140,ev c.d.a 144]
      (checked s x y (atByte c.d.a.entry (if x.toNat ≤ y.toNat then 148 else 280))) := by
  have one : Route c s [ev c.d.a 140] (tested s x y) := by
    refine quiet (i := 35) (op := .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compare,lhs,rhs]
  have pq : (tested s x y).pc = atByte c.d.a.entry 144 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 144])
  refine quiet (i := 36) (op := .bCond .HI 136) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x y).pstate = Quic.Vget.ARM64.compareFlags x y := rfl
  by_cases ok : x.toNat ≤ y.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

end Quic.CheckEvent.ARM64
