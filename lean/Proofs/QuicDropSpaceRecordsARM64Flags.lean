import Proofs.QuicDropSpaceRecordsBits
import Proofs.QuicDropSpaceRecordsARM64Lookup

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}


def testFlags (a : Word) : PState := { n := a.msb, z := a == 0, c := false, v := false }

theorem testImm (s : State) (r : BitVec 5) (mask : Word) :
    program.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr r) mask) s =
      (s.setPState (testFlags (reg s r &&& mask))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execLogicalImm,evalLogical,State.writeReg,
    State.readReg,testFlags,State.writeReg64,RegFile.write,Reg.xzr,reg]

theorem andImm (s : State) (mask : Word) :
    program.evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 22) mask) s =
      (set s 9 (reg s 22 &&& mask)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execLogicalImm,evalLogical,State.writeReg,
    State.readReg,set,reg]

theorem branchZero (b : Buffers) (s : State) (n : Nat) (disp : Word) (v : Bool)
    (pc : s.pc = addr b.base n) (branch : addr b.base n + disp = addr b.base 12)
    (z : (!s.pstate.z) = v) :
    program.evalInst (.bCond .EQ disp) s =
      s.setPC (addr b.base (if v then n+1 else 12)) := by
  change (if s.pstate.z then s.setPC (s.pc + disp) else s.advancePC) = _
  rw [pc,branch,advanceEq (b := b) pc,← z]
  cases s.pstate.z <;> rfl

theorem unpack (s : State) :
    program.evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 22) 16 23) s =
      (set s 9 ((reg s 22 >>> (16 : Nat)) &&& 255)).advancePC := by
  change (set s 9 (evalBitfield .W64 .UBFM (reg s 9) (reg s 22) 16 23)).advancePC = _
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [evalBitfield,eq,show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide]

theorem shift (s : State) :
    program.evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 22) 24 63) s =
      (set s 9 (reg s 22 >>> (24 : Nat))).advancePC := by
  change (set s 9 (evalBitfield .W64 .UBFM (reg s 9) (reg s 22) 24 63)).advancePC = _
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [evalBitfield,eq]

theorem cmpZ (a b : Word) : (AddWithCarry64 a (~~~b) true).2.z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64,BitVec.setWidth_add,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
    bv_omega
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

theorem sameSpace (a b : Nat) (small : b < 3) :
    (AddWithCarry64 (w (packetSpace a)) (~~~w b) true).2.z = decide (packetSpace a = b) := by
  rw [cmpZ]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [wn (spaceBound _),wn (by omega)] at this
    exact this
  · exact congrArg w

structure Next (c : Call os) (d : Bytes) (i : Nat) (s : State) : Prop extends Config c d s where
  idx : reg s 21 = w (i+1)

structure Seen (c : Call os) (d : Bytes) (i : Nat) (s : State) : Prop extends Next c d i s where
  x0 : reg s 0 = offset c.a.b.state (position c.a.r i)
  x22 : reg s 22 = w (info d c.a.r i)

theorem Next.back (h : Next c d i s) (pc : s.pc = addr c.a.b.base 12) : Ready c (i+1) d s :=
  ⟨h.toConfig,pc,h.idx⟩

end Quic.DropSpaceRecords.ARM64
