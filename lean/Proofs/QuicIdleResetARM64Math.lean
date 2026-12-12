import Proofs.QuicIdleResetARM64Through

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)
def putReg (s : State) (r : BitVec 5) (v : Word) := s.writeReg64 (.gpr r) v

@[simp] theorem ptrPC (s : State) (r : BitVec 5) : ptr (atPC base i s) r = ptr s r := rfl
@[simp] theorem ptrFlags (s : State) (r : BitVec 5) : ptr (s.setPState flags) r = ptr s r := rfl

theorem setSelf (s : State) (r : BitVec 5) (w : Word) (h : r ≠ 31) :
    ptr (putReg s r w) r = w := by
  unfold putReg
  rw [getWrite _ _ _ _ h, if_pos rfl]

theorem setOther (s : State) (a r : BitVec 5) (w : Word) (h : a ≠ 31) (diff : r ≠ a) :
    ptr (putReg s a w) r = ptr s r := by
  unfold putReg
  rw [getWrite _ _ _ _ h, if_neg diff]

theorem pcJump (base : Word) (i j : Nat) (s : State) (ip : s.pc = addr base i)
    (d : Word) (target : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc+d) = s.setPC (addr base j) := by
  simp only [ip, addr, BitVec.add_assoc, target]

theorem stepJump (base : Word) (i j : Nat) (s : State) (d : Word)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (decoded : decode words[i] = some (.b d))
    (target : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    Fetched (program base) s [plain base i] (atPC base j s) := by
  refine step1 base i valid s _ (.b d) decoded ip alive image ?_ ?_
  · exact pcJump base i j s ip d target
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, ip]

theorem stepMove (base : Word) (i : Nat) (s : State) (r : BitVec 5) (op : MoveWideOp)
    (imm : BitVec 16) (n : Word) (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (decoded : decode words[i] = some (.moveWide .W64 op (.gpr r) imm 0))
    (value : (match op with | .MOVZ => imm.zeroExtend 64 | .MOVN => ~~~(imm.zeroExtend 64)
                            | .MOVK => (ptr s r &&& ~~~(0xffff#64)) ||| imm.zeroExtend 64) = n) :
    Fetched (program base) s [plain base i] (atPC base (i+1) (putReg s r n)) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · rw [← value]
    cases op <;>
      simp only [program, Program.evalInst, execInstWithSvc, execMoveWide, BitVec.shiftLeft_zero,
        State.readReg, State.writeReg] <;>
      exact pcAdvance base i _ ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, ip]

theorem stepZero (base : Word) (i j : Nat) (s : State) (r : BitVec 5) (flip : Bool) (d : Word)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (decoded : decode words[i] = some (.cbz .W64 flip (.gpr r) d))
    (target : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    Fetched (program base) s [plain base i]
      (atPC base (if (decide (ptr s r = 0)) != flip then j else i+1) s) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · change (if (if flip then (ptr s r == 0#64) != true else ptr s r == 0#64)
        then s.setPC (s.pc+d) else s.advancePC) = _
    have eq : (ptr s r == 0#64) = decide (ptr s r = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      rfl
    rw [eq]
    cases flip <;> cases z : decide (ptr s r = 0)
    · exact pcAdvance base i s ip
    · exact pcJump base i j s ip d target
    · exact pcJump base i j s ip d target
    · exact pcAdvance base i s ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, ip]

def addFlags (s : State) (r : BitVec 5) (a b : Word) : State :=
  (putReg s r (a+b)).setPState (AddWithCarry64 a b false).2

theorem addCarry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide ((a+b).toNat < b.toNat) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have maxA := a.isLt
  have maxB := b.isLt
  have sumNat : sum.toNat = a.toNat + b.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat, BitVec.toNat_add]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem addResult (a b : Word) : (AddWithCarry64 a b false).1 = a+b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

theorem stepAdd (base : Word) (i : Nat) (s : State) (dst a b : BitVec 5)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (decoded : decode words[i] = some
      (.addSubShift .W64 .ADDS (.gpr dst) (.gpr a) (.gpr b) .LSL 0)) :
    Fetched (program base) s [plain base i] (atPC base (i+1) (addFlags s dst (ptr s a) (ptr s b))) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · have unshifted : shift64 (ptr s b) .LSL 0 = ptr s b := by simp [shift64]
    change ((s.writeReg64 (.gpr dst) (AddWithCarry64 (ptr s a) (shift64 (ptr s b) .LSL 0) false).1).setPState (AddWithCarry64 (ptr s a) (shift64 (ptr s b) .LSL 0) false).2).advancePC = _
    rw [unshifted, addResult]
    exact pcAdvance base i _ ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, ip]

theorem stepCond (base : Word) (i j : Nat) (s : State) (k : CondCode) (d : Word)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (decoded : decode words[i] = some (.bCond k d))
    (target : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    Fetched (program base) s [plain base i]
      (atPC base (if ConditionHolds k s.pstate then j else i+1) s) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · change (if ConditionHolds k s.pstate then s.setPC (s.pc+d) else s.advancePC) = _
    split
    · exact pcJump base i j s ip d target
    · exact pcAdvance base i s ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, ip]

theorem stepSPRead (base : Word) (i : Nat) (s : State) (r : BitVec 5) (offset : Word)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i) (align : s.spAligned = true)
    (allowed : s.mem.canRead (s.sp + offset) 8 = true)
    (decoded : decode words[i] = some (.ldr .W64 .X64 false (.gpr r) (.Offset .sp offset))) :
    Fetched (program base) s [(addr base i, [(s.sp+offset, 8)], [])]
      (atPC base (i+1) (putReg s r (s.mem.read64 (s.sp+offset)))) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canRead (s.sp+offset) 8) then _ else _) = _
    rw [allowed]
    exact pcAdvance base i _ ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, State.readReg64, ip]

theorem stepRegRead (base : Word) (i : Nat) (s : State) (r k : BitVec 5) (offset : Word)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (allowed : s.mem.canRead (ptr s k + offset) 8 = true)
    (decoded : decode words[i] = some (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr k) offset))) :
    Fetched (program base) s [(addr base i, [(ptr s k+offset, 8)], [])]
      (atPC base (i+1) (putReg s r (s.mem.read64 (ptr s k+offset)))) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · rw [loadedWord base s r k offset allowed]
    exact pcAdvance base i _ ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, ip, ptr]

theorem stepRegStore (base : Word) (i : Nat) (s : State) (r k : BitVec 5) (offset : Word)
    (valid : i < words.length) (image : HasImage base s.mem)
    (alive : s.status = .Running) (ip : s.pc = addr base i)
    (allowed : s.mem.canWrite (ptr s k + offset) 8 = true)
    (decoded : decode words[i] = some (.str .X64 (.gpr r) (.Offset (.gpr k) offset))) :
    Fetched (program base) s [(addr base i, [], [(ptr s k+offset, 8)])]
      (atPC base (i+1) (s.setMem (s.mem.write64 (ptr s k+offset) (ptr s r)))) := by
  refine step1 base i valid s _ _ decoded ip alive image ?_ ?_
  · change (if !(s.mem.canWrite (ptr s k+offset) 8) then _ else _) = _
    rw [allowed]
    exact pcAdvance base i _ ip
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, ip, ptr]

end Quic.IdleReset.ARM64
