import Proofs.QuicCheckEventARM64Sizes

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

theorem maskCheck (w : Address) : w &&& 7#64 = 0#64 ↔ w.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact Iff.of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod w.toNat 3))

theorem shiftCheck (w : Address) : w >>> (62 : Nat) = 0#64 ↔ w.toNat < 2^62 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change w.toNat / 4611686018427387904 = 0 ↔ _
  omega

def masking (v : Address) : PState := {n := v.msb, z := v == 0, c := false, v := false}

theorem testImm (base : Word) (s : State) (r : BitVec 5) (mask : Word) :
    (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr r) mask) s =
      (s.setPState (masking (s.readReg64 (.gpr r) &&& mask))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execLogicalImm,evalLogical,State.writeReg,
    State.readReg,masking,State.writeReg64,RegFile.write,Reg.xzr]

theorem checkAligned (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .aligned
      (if (field c 0).toNat % 8 = 0 then (.test .fits) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sz⟩ := h.fact
  let q := (s.setPState (masking ((field c 0) &&& 7))).advancePC
  have mid : Route c s [ev c.d.a 32] q := by
    refine quiet (i := 8) (op := .logicalImm .W64 .ANDS .xzr (.gpr 4) 7)
      (by decide) h.pc h.running h.kept rfl rfl ?_
    have v : s.readReg64 (.gpr 4) = (field c 0) := sz
    rw [testImm,v]
  have ready : Live c q :=
    ⟨h.kept,h.running,h.sp,h.vec,h.saved,h.fp,h.lr,h.event,h.room,h.output⟩
  have pq : q.pc = atByte c.d.a.entry 36 := by
    have prev : s.pc = atByte c.d.a.entry 32 := h.pc
    change s.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  let target := atByte c.d.a.entry (if (field c 0).toNat % 8 = 0 then 40 else 280)
  have last : Route c q [ev c.d.a 36] (q.setPC target) := by
    refine quiet (i := 9) (op := .bCond .NE 244) (by decide)
      pq ready.running ready.kept rfl rfl ?_
    have z : q.pstate = masking ((field c 0) &&& 7) := rfl
    by_cases ok : (field c 0).toNat % 8 = 0 <;>
      simp [target,Program.evalInst,execInstWithSvc,ConditionHolds,z,masking,State.readReg,
        maskCheck,ok,pq,State.advancePC,State.setPC,atByte,BitVec.add_assoc]
  have live : Live c (q.setPC target) := ⟨ready.kept,ready.running,ready.sp,ready.vec,ready.saved,
    ready.fp,ready.lr,ready.event,ready.room,ready.output⟩
  refine ⟨_,mid.append last,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat % 8 = 0 <;> simp only [ok,target,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat % 8 = 0
    · simp only [if_pos ok];exact ⟨fit,avail,sz⟩
    · simp only [if_neg ok];exact True.intro

theorem checkBadCode (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .badCode
      (if (field c 24).toNat < 2^62 then (.last .good) else (.last .bad)) := by
  intro s h
  have fit : 32 ≤ c.d.a.count := h.fact
  have first := read260 h.toLive h.pc (by omega)
  let t := set s 5 (field c 24)
  have g : Live c t := h.toLive.setReg (r := 5) (by decide) (by decide) (field c 24)
  have here : t.pc = atByte c.d.a.entry 264 := by
    have prev : s.pc = atByte c.d.a.entry 260 := h.pc
    change s.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  have sz : reg t 5 = (field c 24) := rfl
  let q := set t 5 ((field c 24) >>> 62)
  have mid := op264 g here sz
  have ready : Live c q := g.setReg (r := 5) (by decide) (by decide) ((field c 24) >>> 62)
  have pq : q.pc = atByte c.d.a.entry 268 := by
    have prev : t.pc = atByte c.d.a.entry 264 := here
    change t.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  let target := atByte c.d.a.entry (if (field c 24).toNat < 2^62 then 272 else 280)
  have last : Route c q [ev c.d.a 268] (q.setPC target) := by
    refine quiet (i := 67) (op := .cbz .W64 true (.gpr 5) 12) (by decide)
      pq ready.running ready.kept rfl rfl ?_
    have z : q.readReg64 (.gpr 5) = ((field c 24) >>> 62) := rfl
    by_cases ok : (field c 24).toNat < 2^62 <;>
      simp [target,Program.evalInst,execInstWithSvc,ConditionHolds,z,masking,State.readReg,
        shiftCheck,ok,pq,State.advancePC,State.setPC,atByte,BitVec.add_assoc] <;>
      erw [z] <;> simp [shiftCheck,ok]
  have live : Live c (q.setPC target) := ⟨ready.kept,ready.running,ready.sp,ready.vec,ready.saved,
    ready.fp,ready.lr,ready.event,ready.room,ready.output⟩
  refine ⟨_,first.append (mid.append last),live,?_,?_⟩
  · by_cases ok : (field c 24).toNat < 2^62 <;> simp only [ok,target,if_true,if_false] <;> rfl
  · by_cases ok : (field c 24).toNat < 2^62
    · simp only [if_pos ok];exact True.intro
    · simp only [if_neg ok];exact True.intro

end Quic.CheckEvent.ARM64
