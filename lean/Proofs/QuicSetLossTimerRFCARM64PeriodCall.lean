import Expected.QuicSetLossTimerRFCARM64PeriodCall
import Proofs.QuicSetLossTimerRFCARM64LossStep
import Proofs.QuicPTOPeriodUncappedARM64Equal
import Proofs.QuicCloseTimerARM64Prefix

import Expected.QuicSetLossTimerRFCARM64ProbeAccess

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart smoothOffset varianceOffset delayOffset countOffset connectionSize)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage subApart word_roundtrip write64_canRead write64_canWrite
  write64_readOutside)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private def displacement (path : ProbeCall) : Word := match path with
  | .inFlight => -0x1584
  | .antiDeadlock => -0x1608

private theorem invoke (path : ProbeCall) (base : Word) :
    addr base (path.first + 3) + displacement path = ptoBase base ∧
    addr base (path.first + 3) + 4 = addr base path.resume := by
  cases path <;> simp [ProbeCall.first, ProbeCall.resume, addr, displacement, ptoBase,
    Artifact.calleeOffset, BitVec.add_assoc]

private theorem addrAfter (base : Word) (n : Nat) :
    addr base n + 4 = addr base (n + 1) := by
  simp [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem addrStack (base : Word) (s : State) (r : Reg) (offset : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD r .sp offset false) s =
      (s.writeReg64 r (s.sp + offset.zeroExtend 64)).advancePC := by
  change (s.writeReg64 r (AddWithCarry64 s.sp (offset.zeroExtend 64) false).1).advancePC = _
  rw [noCarryAdd]

private theorem codeFits (path : ProbeCall) (j : Nat) (hj : j < 4) : path.first + j < words.length := by
  change path.first + j < 113
  cases path <;> simp only [ProbeCall.first] <;> omega

private theorem decode0 (path : ProbeCall) :
    decode (getElem words path.first (codeFits path 0 (by decide))) =
      some (.str .X64 .x1 (.Offset .sp 48)) := by cases path <;> decide +kernel

private theorem decode1 (path : ProbeCall) :
    decode (getElem words (path.first + 1) (codeFits path 1 (by decide))) =
      some (.addSubImm .W64 .ADD .x1 .sp 48 false) := by cases path <;> decide +kernel

private theorem decode2 (path : ProbeCall) :
    decode (getElem words (path.first + 2) (codeFits path 2 (by decide))) =
      some (.addSubImm .W64 .ADD .x2 .sp 56 false) := by cases path <;> decide +kernel

private theorem decode3 (path : ProbeCall) :
    decode (getElem words (path.first + 3) (codeFits path 3 (by decide))) =
      some (.bl (displacement path)) := by cases path <;> decide +kernel

private theorem storeIndex (base : Word) (s : State) (alignment : s.spAligned = true)
    (permission : s.mem.canWrite (s.sp + 48) 8 = true) :
    (program base).evalInst (.str .X64 .x1 (.Offset .sp 48)) s =
      (s.setMem (s.mem.write64 (s.sp + 48) (ptr s 1))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  change (if !(s.mem.canWrite (s.sp + 48) 8) then _ else _) = _
  rw [permission]
  rfl

private theorem periodPassive {start ret : State}
    (kept : ∀ i : BitVec 5, 7 ≤ i.toNat → ptr ret i = ptr start i)
    (raw : ret.regs.read 31 = start.regs.read 31)
    (ambientEq : Quic.PTOPeriodUncapped.ARM64.ambient ret = Quic.PTOPeriodUncapped.ARM64.ambient start) :
    passive ret = passive start := by
  unfold passive
  rw [raw]
  have rest := congrArg (fun s : State => {s with sp := 0, pstate := PState.zero}) ambientEq
  rw [kept 18 (by decide),
      kept 23 (by decide),
      kept 24 (by decide),
      kept 25 (by decide),
      kept 26 (by decide),
      kept 27 (by decide),
      kept 28 (by decide)]
  exact congrArg (fun s : State => (s, ptr start 18, ptr start 23, ptr start 24, ptr start 25,
    ptr start 26, ptr start 27, ptr start 28, start.regs.read 31)) rest

theorem period_access_equal : PeriodAccessExpected := by
  intro path base s entry
  let n := path.first
  let m := s.mem.write64 (s.sp + 48) (ptr s 1)
  let a := (s.setMem m).setPC (addr base (n + 1))
  let b := (a.writeReg64 .x1 (s.sp + 48)).setPC (addr base (n + 2))
  let c := (b.writeReg64 .x2 (s.sp + 56)).setPC (addr base (n + 3))
  let start := (c.writeReg64 .lr (addr base path.resume)).setPC (ptoBase base)
  have stackAlign : s.spAligned = true := by
    have mask : s.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact entry.stackAligned
    simp [State.spAligned, mask]
  have readConn (offset : Nat) (fit : offset + 8 ≤ connectionSize) :
      m.read64 (ptr s 0 + BitVec.ofNat 64 offset) =
        s.mem.read64 (ptr s 0 + BitVec.ofNat 64 offset) := by
    apply write64_readOutside
    simpa only [BitVec.add_zero] using subApart entry.connInput (i := offset) (j := 0)
      (m := 8) (n := 8) fit (by decide)
  have payload : Quic.PTOPeriodUncapped.ARM64.inputs start = periodInputs s := by
    change Quic.PTOPeriodUncapped.readInputs m.read64 ⟨ptr s 0, s.sp + 48, s.sp + 56⟩ = _
    unfold Quic.PTOPeriodUncapped.readInputs periodInputs
    have smooth : m.read64 (ptr s 0 + smoothOffset) =
        s.mem.read64 (ptr s 0 + smoothOffset) := readConn 0x8e0 (by decide)
    have variance : m.read64 (ptr s 0 + varianceOffset) =
        s.mem.read64 (ptr s 0 + varianceOffset) := readConn 0x8e8 (by decide)
    have delay : m.read64 (ptr s 0 + delayOffset) =
        s.mem.read64 (ptr s 0 + delayOffset) := readConn 0x830 (by decide)
    have count : m.read64 (ptr s 0 + countOffset) =
        s.mem.read64 (ptr s 0 + countOffset) := readConn 0x8f8 (by decide)
    rw [show Quic.PTOPeriodUncapped.smoothOffset = smoothOffset from rfl,
      show Quic.PTOPeriodUncapped.varianceOffset = varianceOffset from rfl,
      show Quic.PTOPeriodUncapped.delayOffset = delayOffset from rfl,
      show Quic.PTOPeriodUncapped.countOffset = countOffset from rfl]
    simp only [smooth, variance, delay, count]
    rw [word_roundtrip]
  have callee : Quic.PTOPeriodUncapped.ARM64.Entry (ptoBase base) start := by
    refine ⟨stableImage entry.periodImage entry.inputPeriodCode, rfl, entry.running, entry.stackAligned,
      entry.returnAligned, entry.connExtent, entry.inputExtent, entry.outputExtent,
      entry.connInput, entry.connOutput, entry.inputOutput, entry.outputPeriodCode,
      write64_canRead _ _ _ _ _ entry.inputReadable,
      write64_canRead _ _ _ _ _ entry.varianceReadable,
      write64_canRead _ _ _ _ _ entry.smoothReadable,
      write64_canRead _ _ _ _ _ entry.delayReadable,
      write64_canRead _ _ _ _ _ entry.countReadable, ?_⟩
    change m.canWrite (s.sp + 56) 8 = true
    rw [write64_canWrite]
    exact entry.outputWritable
  obtain ⟨ret, called, memory, normal, bound⟩ := Quic.PTOPeriodUncapped.ARM64.equal_platform (ptoBase base) start callee
  obtain ⟨pc, stack, running, result, kept, ambientEq⟩ := normal.normal
  have stable := periodPassive kept normal.reserved ambientEq
  refine ⟨start, ret, ?_, payload, ⟨called, stable⟩, pc, running, stack, ?_, payload ▸ result, ?_, bound, rfl, rfl, rfl⟩
  · change Retired (program base) s
      [(addr base n, [], [(s.sp + 48, 8)]), (addr base (n + 1), [], []),
       (addr base (n + 2), [], []), (addr base (n + 3), [], [])] start
    refine fetchedAt ⟨n, codeFits path 0 (by decide)⟩ entry.timerImage entry.running entry.pc
      (decode0 path) (by simp [observe, Quic.PTOPeriod.ARM64.observe, n, entry.pc]) (t := a) (stable := (passivePC _ _).trans (passiveMem s m)) ?_ ?_
    · rw [storeIndex base s stackAlign entry.inputWritable]
      simp [m, a, State.setMem, State.setPC, State.advancePC, entry.pc]
      exact addrAfter base n
    have code : HasImage base m := stableImage entry.timerImage entry.inputTimerCode
    refine fetchedAt ⟨n + 1, codeFits path 1 (by decide)⟩ code entry.running rfl
      (decode1 path) rfl (t := b) (stable := (passivePC _ _).trans (passiveR1 a (s.sp + 48))) ?_ ?_
    · rw [addrStack]
      simp [a, b, State.setMem, State.setPC, State.advancePC, State.writeReg64, State.writeReg]
      exact addrAfter base (n + 1)
    refine fetchedAt ⟨n + 2, codeFits path 2 (by decide)⟩ code entry.running rfl
      (decode2 path) rfl (t := c) (stable := (passivePC _ _).trans (passiveR2 b (s.sp + 56))) ?_ ?_
    · rw [addrStack]
      simp [a, b, c, State.setMem, State.setPC, State.advancePC, State.writeReg64, State.writeReg]
      exact addrAfter base (n + 2)
    refine fetchedAt ⟨n + 3, codeFits path 3 (by decide)⟩ code entry.running rfl
      (decode3 path) rfl (t := start) (stable := (passivePC _ _).trans (passiveR30 c (addr base path.resume))) ?_ (.done _)
    change ((c.writeReg64 .lr (c.pc + 4)).setPC (c.pc + displacement path)) = start
    rw [show c.pc = addr base (path.first + 3) from rfl, (invoke path base).1, (invoke path base).2]
  · rw [memory, Quic.PTOPeriodUncapped.ARM64.referenceMemory, payload]
    unfold periodCallMemory
    cases (Quic.PTOPeriodUncapped.result (periodInputs s)).2 <;> rfl
  · intro i hi lr
    have ne1 : i ≠ 1#5 := by intro eq; subst i; contradiction
    have ne2 : i ≠ 2#5 := by intro eq; subst i; contradiction
    change i ≠ 30#5 at lr
    rw [show ptr ret i = ptr start i from kept i hi]
    simp [start, c, b, a, ptr, State.setPC, State.setMem, State.writeReg64, State.writeReg,
      State.readReg64, RegFile.read, RegFile.write, ne1, ne2, lr]

theorem period_call_equal : PeriodCallExpected := by
  intro path base s entry
  obtain ⟨start, ret, call, input, leaf, pc, ready, sp, mem, status, keep, bound, _⟩ :=
    period_access_equal path base s entry
  exact ⟨start, ret, call, input, leaf, pc, ready, sp, mem, status, keep, bound⟩

end Quic.SetLossTimer.RFC9002.ARM64
