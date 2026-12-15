import Proofs.QuicCheckEventARM64Nested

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

theorem setup24 (h : At c (.last .addr24) s) :
    ∃ z, Route c s [ev c.d.a 148,ev c.d.a 152,ev c.d.a 156] z ∧
      Passed c 24 156 z := by
  have pc : s.pc = atByte c.d.a.entry 148 := h.pc
  let q := set s 0 (atByte c.d.a.event 24)
  let u := set q 1 c.d.a.output
  let z := (u.writeReg64 .lr (atByte c.d.a.entry 156+4)).setPC (c.d.a.entry-48)
  have a : Route c s [ev c.d.a 148] q := by
    refine quiet (i := 37) (op := .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 24 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    change set s 0 (AddWithCarry64 (reg s 0) ((24 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry,h.event];rfl
  have pq : q.pc = atByte c.d.a.entry 152 := by change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have b : Route c q [ev c.d.a 152] u := by
    refine quiet (i := 38) (op := .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 2) .LSL 0)
      (by decide) pq h.running h.kept rfl rfl ?_
    have out : q.readReg64 (.gpr 2) = c.d.a.output := h.output
    simp [Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
      set,u,← out,State.readReg64]
  have pu : u.pc = atByte c.d.a.entry 156 := by change q.pc+4 = _;rw [pq,atByte,BitVec.add_assoc];rfl
  have call : Route c u [ev c.d.a 156] z := by
    refine quiet (i := 39) (op := .bl (-204)) (by decide) pu h.running h.kept rfl rfl ?_
    change (u.writeReg64 .lr (u.pc+4)).setPC (u.pc + (-204)) = _
    have eq : u.pc + (-204) = c.d.a.entry-48 := by rw [pu];unfold atByte;bv_omega
    rw [eq,pu]
  refine ⟨z,a.append (b.append call),h.kept,h.running,h.sp,h.vec,?_,h.fp,h.lr,rfl,rfl,rfl,rfl⟩
  intro x lo hi
  have h0 : x ≠ 0#5 := by bv_omega
  have h1 : x ≠ 1#5 := by bv_omega
  have h30 : x ≠ 30#5 := by bv_omega
  apply Eq.trans _ (h.saved x lo hi)
  simp [z,u,q,set,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,h0,h1,h30,
    h0.symm,h1.symm,h30.symm]

theorem setup32 (h : At c (.last .addr32) s) :
    ∃ z, Route c s [ev c.d.a 184,ev c.d.a 188,ev c.d.a 192] z ∧
      Passed c 32 192 z := by
  have pc : s.pc = atByte c.d.a.entry 184 := h.pc
  let q := set s 0 (atByte c.d.a.event 32)
  let u := set q 1 c.d.a.output
  let z := (u.writeReg64 .lr (atByte c.d.a.entry 192+4)).setPC (c.d.a.entry-48)
  have a : Route c s [ev c.d.a 184] q := by
    refine quiet (i := 46) (op := .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 32 false)
      (by decide) pc h.running h.kept rfl rfl ?_
    change set s 0 (AddWithCarry64 (reg s 0) ((32 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry,h.event];rfl
  have pq : q.pc = atByte c.d.a.entry 188 := by change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have b : Route c q [ev c.d.a 188] u := by
    refine quiet (i := 47) (op := .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 2) .LSL 0)
      (by decide) pq h.running h.kept rfl rfl ?_
    have out : q.readReg64 (.gpr 2) = c.d.a.output := h.output
    simp [Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,
      set,u,← out,State.readReg64]
  have pu : u.pc = atByte c.d.a.entry 192 := by change q.pc+4 = _;rw [pq,atByte,BitVec.add_assoc];rfl
  have call : Route c u [ev c.d.a 192] z := by
    refine quiet (i := 48) (op := .bl (-240)) (by decide) pu h.running h.kept rfl rfl ?_
    change (u.writeReg64 .lr (u.pc+4)).setPC (u.pc + (-240)) = _
    have eq : u.pc + (-240) = c.d.a.entry-48 := by rw [pu];unfold atByte;bv_omega
    rw [eq,pu]
  refine ⟨z,a.append (b.append call),h.kept,h.running,h.sp,h.vec,?_,h.fp,h.lr,rfl,rfl,rfl,rfl⟩
  intro x lo hi
  have h0 : x ≠ 0#5 := by bv_omega
  have h1 : x ≠ 1#5 := by bv_omega
  have h30 : x ≠ 30#5 := by bv_omega
  apply Eq.trans _ (h.saved x lo hi)
  simp [z,u,q,set,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,h0,h1,h30,
    h0.symm,h1.symm,h30.symm]

end Quic.CheckEvent.ARM64
