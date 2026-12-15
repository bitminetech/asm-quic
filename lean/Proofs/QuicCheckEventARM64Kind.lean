import Proofs.QuicCheckEventARM64Compare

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
theorem cmp52 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 52) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 52,ev c.d.a 56]
      (checked s x 1 (atByte c.d.a.entry (if x.toNat = 1 then 112 else 60))) := by
  have one : Route c s [ev c.d.a 52] (tested s x 1) := by
    refine quiet (i := 13) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 1 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 1).pc = atByte c.d.a.entry 56 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 56])
  refine quiet (i := 14) (op := .bCond .EQ 56) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 1).pstate = Quic.Vget.ARM64.compareFlags x 1 := rfl
  by_cases ok : x.toNat = 1 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp60 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 60) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 60,ev c.d.a 64]
      (checked s x 2 (atByte c.d.a.entry (if x.toNat = 2 then 164 else 68))) := by
  have one : Route c s [ev c.d.a 60] (tested s x 2) := by
    refine quiet (i := 15) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 2 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 2).pc = atByte c.d.a.entry 64 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 64])
  refine quiet (i := 16) (op := .bCond .EQ 100) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 2).pstate = Quic.Vget.ARM64.compareFlags x 2 := rfl
  by_cases ok : x.toNat = 2 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp68 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 68) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 68,ev c.d.a 72]
      (checked s x 3 (atByte c.d.a.entry (if x.toNat = 3 then 200 else 76))) := by
  have one : Route c s [ev c.d.a 68] (tested s x 3) := by
    refine quiet (i := 17) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 3 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 3).pc = atByte c.d.a.entry 72 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 72])
  refine quiet (i := 18) (op := .bCond .EQ 128) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 3).pstate = Quic.Vget.ARM64.compareFlags x 3 := rfl
  by_cases ok : x.toNat = 3 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp76 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 76) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 76,ev c.d.a 80]
      (checked s x 4 (atByte c.d.a.entry (if x.toNat = 4 then 212 else 84))) := by
  have one : Route c s [ev c.d.a 76] (tested s x 4) := by
    refine quiet (i := 19) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 4 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 4).pc = atByte c.d.a.entry 80 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 80])
  refine quiet (i := 20) (op := .bCond .EQ 132) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 4).pstate = Quic.Vget.ARM64.compareFlags x 4 := rfl
  by_cases ok : x.toNat = 4 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp84 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 84) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 84,ev c.d.a 88]
      (checked s x 5 (atByte c.d.a.entry (if x.toNat = 5 then 240 else 92))) := by
  have one : Route c s [ev c.d.a 84] (tested s x 5) := by
    refine quiet (i := 21) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 5 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 5).pc = atByte c.d.a.entry 88 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 88])
  refine quiet (i := 22) (op := .bCond .EQ 152) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 5).pstate = Quic.Vget.ARM64.compareFlags x 5 := rfl
  by_cases ok : x.toNat = 5 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp92 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 92) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 92,ev c.d.a 96]
      (checked s x 6 (atByte c.d.a.entry (if x.toNat = 6 then 252 else 100))) := by
  have one : Route c s [ev c.d.a 92] (tested s x 6) := by
    refine quiet (i := 23) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 6 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 6).pc = atByte c.d.a.entry 96 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 96])
  refine quiet (i := 24) (op := .bCond .EQ 156) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 6).pstate = Quic.Vget.ARM64.compareFlags x 6 := rfl
  by_cases ok : x.toNat = 6 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp100 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 100) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 100,ev c.d.a 104]
      (checked s x 7 (atByte c.d.a.entry (if x.toNat = 7 then 252 else 108))) := by
  have one : Route c s [ev c.d.a 100] (tested s x 7) := by
    refine quiet (i := 25) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 7 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 7).pc = atByte c.d.a.entry 104 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 104])
  refine quiet (i := 26) (op := .bCond .EQ 148) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 7).pstate = Quic.Vget.ARM64.compareFlags x 7 := rfl
  by_cases ok : x.toNat = 7 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp112 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 112) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 112,ev c.d.a 116]
      (checked s x 64 (atByte c.d.a.entry (if 64 ≤ x.toNat then 120 else 280))) := by
  have one : Route c s [ev c.d.a 112] (tested s x 64) := by
    refine quiet (i := 28) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 64 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 64).pc = atByte c.d.a.entry 116 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 116])
  refine quiet (i := 29) (op := .bCond .CC 164) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 64).pstate = Quic.Vget.ARM64.compareFlags x 64 := rfl
  by_cases ok : 64 ≤ x.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp164 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 164) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 164,ev c.d.a 168]
      (checked s x 120 (atByte c.d.a.entry (if x.toNat = 120 then 172 else 280))) := by
  have one : Route c s [ev c.d.a 164] (tested s x 120) := by
    refine quiet (i := 41) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 120 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 120).pc = atByte c.d.a.entry 168 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 168])
  refine quiet (i := 42) (op := .bCond .NE 112) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 120).pstate = Quic.Vget.ARM64.compareFlags x 120 := rfl
  by_cases ok : x.toNat = 120 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp176 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 176) {x : Address} (lhs : reg s 5 = x) :
    Route c s [ev c.d.a 176,ev c.d.a 180]
      (checked s x 48 (atByte c.d.a.entry (if x.toNat ≤ 48 then 184 else 280))) := by
  have one : Route c s [ev c.d.a 176] (tested s x 48) := by
    refine quiet (i := 44) (op := .addSubImm .W64 .SUBS .xzr (.gpr 5) 48 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 48).pc = atByte c.d.a.entry 180 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 180])
  refine quiet (i := 45) (op := .bCond .HI 100) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 48).pstate = Quic.Vget.ARM64.compareFlags x 48 := rfl
  by_cases ok : x.toNat ≤ 48 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp200 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 200) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 200,ev c.d.a 204]
      (checked s x 32 (atByte c.d.a.entry (if x.toNat = 32 then 208 else 280))) := by
  have one : Route c s [ev c.d.a 200] (tested s x 32) := by
    refine quiet (i := 50) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 32 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 32).pc = atByte c.d.a.entry 204 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 204])
  refine quiet (i := 51) (op := .bCond .NE 76) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 32).pstate = Quic.Vget.ARM64.compareFlags x 32 := rfl
  by_cases ok : x.toNat = 32 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp212 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 212) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 212,ev c.d.a 216]
      (checked s x 32 (atByte c.d.a.entry (if 32 ≤ x.toNat then 220 else 280))) := by
  have one : Route c s [ev c.d.a 212] (tested s x 32) := by
    refine quiet (i := 53) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 32 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 32).pc = atByte c.d.a.entry 216 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 216])
  refine quiet (i := 54) (op := .bCond .CC 64) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 32).pstate = Quic.Vget.ARM64.compareFlags x 32 := rfl
  by_cases ok : 32 ≤ x.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp240 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 240) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 240,ev c.d.a 244]
      (checked s x 24 (atByte c.d.a.entry (if x.toNat = 24 then 248 else 280))) := by
  have one : Route c s [ev c.d.a 240] (tested s x 24) := by
    refine quiet (i := 60) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 24 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 24).pc = atByte c.d.a.entry 244 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 244])
  refine quiet (i := 61) (op := .bCond .NE 36) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 24).pstate = Quic.Vget.ARM64.compareFlags x 24 := rfl
  by_cases ok : x.toNat = 24 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp252 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 252) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 252,ev c.d.a 256]
      (checked s x 32 (atByte c.d.a.entry (if x.toNat = 32 then 260 else 280))) := by
  have one : Route c s [ev c.d.a 252] (tested s x 32) := by
    refine quiet (i := 63) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 32 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 32).pc = atByte c.d.a.entry 256 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 256])
  refine quiet (i := 64) (op := .bCond .NE 24) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 32).pstate = Quic.Vget.ARM64.compareFlags x 32 := rfl
  by_cases ok : x.toNat = 32 <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

end Quic.CheckEvent.ARM64
