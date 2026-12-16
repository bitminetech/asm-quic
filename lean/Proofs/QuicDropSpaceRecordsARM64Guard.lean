import Requirements.QuicRecordAtARM64Equal
import Proofs.QuicDropSpaceRecordsARM64Fetch

namespace Quic.DropSpaceRecords.ARM64

open Arm64

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem unsignedCarry (left right : Word) :
    (AddWithCarry64 left (~~~right) true).2.c = decide (right.toNat ≤ left.toNat) := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  let sum := 1#65 + ((~~~right).setWidth 65 + left.setWidth 65)
  have sumNat : sum.toNat = 2^64 - right.toNat + left.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem loadAt (s : State) (dst src : BitVec 5) (off : Word)
    (readable : s.mem.canRead (reg s src + off) 8 = true) :
    program.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      (set s dst (s.mem.read64 (reg s src + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true at readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.readSized, readable, State.writeReg, reg, set]

theorem compareAt (s : State) (left right : BitVec 5) :
    program.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr left) (.gpr right) .LSL 0) s =
      (s.setPState (AddWithCarry64 (reg s left) (~~~(reg s right)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, reg]

/-- The first loop instruction loads the count, then selects its exit or the
linked record lookup using the unsigned comparison with the logical index. -/
theorem guard (base : Word) (s : State)
    (image : ImageAt base s.mem body) (running : s.status = .Running)
    (pc : s.pc = addr base 12)
    (readable : s.mem.canRead (reg s 19 + 2216) 8 = true) :
    let count := s.mem.read64 (reg s 19 + 2216)
    ∃ t, Fetched s [.fetch (addr base 12), .read (reg s 19 + 2216) 8,
        .fetch (addr base 13), .fetch (addr base 14)] t ∧
      t.pc = addr base (if count.toNat ≤ (reg s 21).toNat then 41 else 15) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      Quic.RecordAt.ARM64.ambient t = Quic.RecordAt.ARM64.ambient s ∧
      t.regs.read 31 = s.regs.read 31 ∧
      ∀ r : BitVec 5, r ≠ 9 → reg t r = reg s r := by
  let count := s.mem.read64 (reg s 19 + 2216)
  let flags := (AddWithCarry64 (reg s 21) (~~~count) true).2
  let load := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2216)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0
  let branch := Instr.bCond .CS 108
  let a := (set s 9 count).setPC (addr base 13)
  let b := (a.setPState flags).setPC (addr base 14)
  let t := b.setPC (addr base (if count.toNat ≤ (reg s 21).toNat then 41 else 15))
  have e0 : program.evalInst (code 12) s = a := by
    rw [show code 12 = load by decide +kernel, loadAt s 9 19 2216 readable]
    simp [a, count, State.advancePC, State.setPC, set, State.writeReg64, pc, addr, BitVec.add_assoc]
  have e1 : program.evalInst (code 13) a = b := by
    rw [show code 13 = compare by decide +kernel, compareAt]
    simp [b, a, set, reg, State.setPC, State.setPState, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read, flags, addr, BitVec.add_assoc]
  have e2 : program.evalInst (code 14) b = t := by
    rw [show code 14 = branch by decide +kernel]
    change (if flags.c then b.setPC (b.pc + 108) else b.advancePC) = t
    have flag : flags.c = decide (count.toNat ≤ (reg s 21#5).toNat) :=
      unsignedCarry _ _
    by_cases h : count.toNat ≤ (reg s 21#5).toNat
    · rw [flag, decide_eq_true h]
      simp [b, t, addr, h, State.setPC, State.setPState, BitVec.add_assoc]
    · rw [flag, decide_eq_false h]
      simp [b, t, addr, h, State.setPC, State.setPState, State.advancePC, BitVec.add_assoc]
  have a0 := stepAt ⟨12, by decide⟩ pc running image e0
  have a1 := stepAt ⟨13, by decide⟩ (show a.pc = addr base 13 by rfl) running image e1
  have a2 := stepAt ⟨14, by decide⟩ (show b.pc = addr base 14 by rfl) running image e2
  refine ⟨t, ?_, rfl, rfl, rfl, running, rfl, rfl, ?_⟩
  · simpa only [show code 12 = load by decide +kernel, show code 13 = compare by decide +kernel,
      show code 14 = branch by decide +kernel, observe, load, compare, branch, pc, reg,
      show a.pc = addr base 13 from rfl, show b.pc = addr base 14 from rfl, List.cons_append,
      List.nil_append] using a0.append (a1.append a2)
  · intro r other
    have r9 : r ≠ 9#5 := other
    simp [t, a, b, reg, set, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read, r9]

end Quic.DropSpaceRecords.ARM64
