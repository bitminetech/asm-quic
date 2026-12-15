import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64TestCount
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

open Quic.RangesRemove.ARM64 (compareCarry compareFlags subCarry)

theorem zeroFlag (a b : Address) :
    (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h' : a - b + b = b := by rw [h, BitVec.zero_add]
    rw [BitVec.sub_add_cancel] at h'
    rw [h']
  · intro h
    rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]

theorem hi_flag (x y : Address) :
    ConditionHolds .HI (compareFlags x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds,compareCarry,zeroFlag]
  apply Bool.eq_iff_iff.mpr
  simp;omega

theorem cmp_effect (s : State) (u v : BitVec 5) :
    (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr u) (.gpr v) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr u)) (s.readReg64 (.gpr v)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, compareFlags, State.writeReg64]

theorem above_effect (s : State) {x y : Address} (h : s.pstate = compareFlags x y) :
    (program 0).evalInst (.bCond .HI 40) s =
      if y.toNat < x.toNat then s.setPC (s.pc+40) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,h,hi_flag]

theorem select_effect (s : State) (h : s.pstate = compareFlags (reg s 12) (reg s 13)) :
    scalar s 13 =
      (s.writeReg64 (.gpr 13) (if reg s 13 ≤ reg s 12 then reg s 12 else reg s 13)).advancePC := by
  change (program 0).evalInst (.condSelect .W64 .CSEL (.gpr 13) (.gpr 12) (.gpr 13) .HI) s = _
  have eq : (if (reg s 13).toNat < (reg s 12).toNat then reg s 12 else reg s 13) =
      (if reg s 13 ≤ reg s 12 then reg s 12 else reg s 13) := by
    split <;> split <;> first | rfl | bv_omega
  rw [← eq]
  simp [Program.evalInst,execInstWithSvc,h,hi_flag,State.readReg,State.writeReg,reg]

end Quic.StreamAdvance.ARM64
