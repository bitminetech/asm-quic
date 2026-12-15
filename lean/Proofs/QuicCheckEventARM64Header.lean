import Proofs.QuicCheckEventARM64Loads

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
theorem cmp12 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 12) {x : Address} (lhs : reg s 3 = x) :
    Route c s [ev c.d.a 12,ev c.d.a 16]
      (checked s x 16 (atByte c.d.a.entry (if 16 ≤ x.toNat then 20 else 280))) := by
  have one : Route c s [ev c.d.a 12] (tested s x 16) := by
    refine quiet (i := 3) (op := .addSubImm .W64 .SUBS .xzr (.gpr 3) 16 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 16).pc = atByte c.d.a.entry 16 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 16])
  refine quiet (i := 4) (op := .bCond .CC 264) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 16).pstate = Quic.Vget.ARM64.compareFlags x 16 := rfl
  by_cases ok : 16 ≤ x.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

theorem cmp24 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 24) {x : Address} (lhs : reg s 4 = x) :
    Route c s [ev c.d.a 24,ev c.d.a 28]
      (checked s x 16 (atByte c.d.a.entry (if 16 ≤ x.toNat then 32 else 280))) := by
  have one : Route c s [ev c.d.a 24] (tested s x 16) := by
    refine quiet (i := 6) (op := .addSubImm .W64 .SUBS .xzr (.gpr 4) 16 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    rw [compareImm,lhs];rfl
  have pq : (tested s x 16).pc = atByte c.d.a.entry 28 := by
    change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 28])
  refine quiet (i := 7) (op := .bCond .CC 252) (by decide) pq h.running h.kept rfl rfl ?_
  have flags : (tested s x 16).pstate = Quic.Vget.ARM64.compareFlags x 16 := rfl
  by_cases ok : 16 ≤ x.toNat <;>
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flags,Quic.Vget.ARM64.compareCarry,
      zeroFlag,ok,checked,tested,pc,State.setPState,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;> omega

end Quic.CheckEvent.ARM64
