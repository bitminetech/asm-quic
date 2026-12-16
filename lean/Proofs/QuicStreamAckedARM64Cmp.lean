import Proofs.QuicStreamAdvanceARM64Cmp
import Proofs.QuicStreamAckedARM64Inserted
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesRemove.ARM64 (compareFlags compareCarry)
open Quic.StreamAdvance.ARM64 (hi_flag zeroFlag)

theorem compare_imm (s : State) :
    scalar s 26 = (s.setPState (compareFlags (reg s 0) 1)).advancePC := by
  change (program 0).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 0) 1 false) s = _
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,reg,
    compareFlags,State.writeReg64]

theorem compare_pair (s : State) (u v : BitVec 5) :
    (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr u) (.gpr v) .LSL 0) s =
      (s.setPState (compareFlags (reg s u) (reg s v))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,
    State.readReg,State.writeReg,compareFlags,State.writeReg64,reg]

theorem ne_effect (s : State) {v : Address} (h : s.pstate = compareFlags v 1) :
    scalar s 27 = if v = 1 then s.advancePC else s.setPC (s.pc + 108) := by
  change (program 0).evalInst (.bCond .NE 108) s = _
  have same : (v.toNat = (1 : Address).toNat) ↔ v = 1 :=
    ⟨BitVec.eq_of_toNat_eq,fun eq => congrArg BitVec.toNat eq⟩
  simp only [Program.evalInst,execInstWithSvc,h,ConditionHolds,zeroFlag,same]
  split <;> simp_all

theorem hi_effect (s : State) {x y : Address} (h : s.pstate = compareFlags x y) :
    scalar s 30 = if x ≤ y then s.advancePC else s.setPC (s.pc+20) := by
  change (program 0).evalInst (.bCond .HI 20) s = _
  simp only [Program.evalInst,execInstWithSvc,h,hi_flag,decide_eq_true_eq]
  split <;> split <;> first | rfl | exfalso; bv_omega

theorem carry_effect (s : State) {x y : Address} (h : s.pstate = compareFlags x y) :
    scalar s 37 = if x < y then s.advancePC else s.setPC (s.pc+32) := by
  change (program 0).evalInst (.bCond .CS 32) s = _
  simp only [Program.evalInst,execInstWithSvc,h,ConditionHolds,compareCarry,decide_eq_true_eq]
  split <;> split <;> first | rfl | exfalso; bv_omega

theorem select_effect (s : State) (h : s.pstate = compareFlags (reg s 22) (reg s 9)) :
    scalar s 32 =
      (s.writeReg64 (.gpr 9) (if reg s 9 ≤ reg s 22 then reg s 22 else reg s 9)).advancePC := by
  change (program 0).evalInst (.condSelect .W64 .CSEL (.gpr 9) (.gpr 22) (.gpr 9) .HI) s = _
  have eq : (if (reg s 9).toNat < (reg s 22).toNat then reg s 22 else reg s 9) =
      (if reg s 9 ≤ reg s 22 then reg s 22 else reg s 9) := by
    split <;> split <;> first | rfl | bv_omega
  rw [← eq]
  simp [Program.evalInst,execInstWithSvc,h,hi_flag,State.readReg,State.writeReg,reg]

end Quic.StreamAcked.ARM64
