import Expected.QuicSetLossTimerRFCARM64LossSchedule
import Proofs.QuicSetLossTimerRFCARM64LossStep
import Proofs.QuicSetLossTimerARM64Space
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe SpaceCoreEntry)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage word_roundtrip write64_canRead write64_canWrite)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private def branch (scan : Scan) : Word := match scan with
  | .loss => -0x1650
  | .probe => -0x16d4

private theorem invoke (scan : Scan) (base : Word) :
    addr base (scan.start + 4) + branch scan = spaceBase base ∧
    addr base (scan.start + 4) + 4 = addr base scan.resume := by
  cases scan <;> simp [Scan.start, Scan.resume, addr, branch, spaceBase, Artifact.calleeOffset, BitVec.add_assoc]

private theorem savesIndex (base : Word) (s : State) (alignment : s.spAligned = true)
    (permission : s.mem.canWrite (s.sp + 48) 8 = true) :
    (program base).evalInst (.str .X64 .x1 (.Offset .sp 48)) s =
      (s.setMem (s.mem.write64 (s.sp + 48) (ptr s 1))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  change (if !(s.mem.canWrite (s.sp + 48) 8) then _ else _) = _
  rw [permission]
  rfl

private theorem addrAfter (base : Word) (n : Nat) :
    addr base n + 4 = addr base (n + 1) := by
  simp [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem addrStack (base : Word) (s : State) (r : Reg) (offset : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD r .sp offset false) s =
      (s.writeReg64 r (s.sp + offset.zeroExtend 64)).advancePC := by
  change (s.writeReg64 r (AddWithCarry64 s.sp (offset.zeroExtend 64) false).1).advancePC = _
  rw [noCarryAdd]

private theorem scans_fit (scan : Scan) (j : Nat) (hj : j < 5) : scan.start + j < words.length := by
  change scan.start + j < 113
  cases scan <;> simp only [Scan.start] <;> omega

private theorem instruction0 (scan : Scan) :
    decode (getElem words (scan.start) (scans_fit scan 0 (by decide))) =
      some (.logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0) := by
  cases scan <;> decide +kernel

private theorem instruction1 (scan : Scan) :
    decode (getElem words (scan.start + 1) (scans_fit scan 1 (by decide))) =
      some (.str .X64 .x1 (.Offset .sp 48)) := by
  cases scan <;> decide +kernel

private theorem instruction2 (scan : Scan) :
    decode (getElem words (scan.start + 2) (scans_fit scan 2 (by decide))) =
      some (.addSubImm .W64 .ADD .x0 .sp 48 false) := by
  cases scan <;> decide +kernel

private theorem instruction3 (scan : Scan) :
    decode (getElem words (scan.start + 3) (scans_fit scan 3 (by decide))) =
      some (.addSubImm .W64 .ADD .x1 .sp 56 false) := by
  cases scan <;> decide +kernel

private theorem instruction4 (scan : Scan) :
    decode (getElem words (scan.start + 4) (scans_fit scan 4 (by decide))) =
      some (.bl (branch scan)) := by
  cases scan <;> decide +kernel

private theorem spacePassive {start ret : State}
    (preserved : ∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → ptr ret i = ptr start i)
    (raw : ret.regs.read 31 = start.regs.read 31)
    (ambientEq : Quic.Space.ARM64.ambient ret = Quic.Space.ARM64.ambient start) :
    passive ret = passive start := by
  unfold passive
  rw [raw]
  have rest := congrArg (fun s : State => {s with sp := 0, pstate := PState.zero}) ambientEq
  rw [preserved 18 (by decide) (by decide),
      preserved 23 (by decide) (by decide),
      preserved 24 (by decide) (by decide),
      preserved 25 (by decide) (by decide),
      preserved 26 (by decide) (by decide),
      preserved 27 (by decide) (by decide),
      preserved 28 (by decide) (by decide)]
  exact congrArg (fun s : State => (s, ptr start 18, ptr start 23, ptr start 24, ptr start 25,
    ptr start 26, ptr start 27, ptr start 28, start.regs.read 31)) rest

theorem lookup_pointers_equal : LookupPointersExpected := by
  intro scan base s entry
  let n := scan.start
  let input := ptr s 20
  let m := s.mem.write64 (s.sp + 48) input
  let t1 := (s.writeReg64 .x1 input).setPC (addr base (n + 1))
  let t2 := (t1.setMem m).setPC (addr base (n + 2))
  let t3 := (t2.writeReg64 .x0 (s.sp + 48)).setPC (addr base (n + 3))
  let t4 := (t3.writeReg64 .x1 (s.sp + 56)).setPC (addr base (n + 4))
  let start := (t4.writeReg64 .lr (addr base scan.resume)).setPC (spaceBase base)
  have stackAlign : s.spAligned = true := by
    have mask : s.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact entry.stackAligned
    simp [State.spAligned, mask]
  have callee : SpaceCoreEntry (spaceBase base) start := by
    refine ⟨entry.running, ?_, rfl, ?_, ?_, ?_, entry.outputSpaceCode⟩
    · exact stableImage entry.calleeImage entry.indexSpaceCode
    · change Quic.Space.Registered.validIndex (m.read64 (s.sp + 48))
      rw [word_roundtrip]
      exact entry.validIndex
    · exact write64_canRead _ _ _ _ _ entry.indexReadable
    · change m.canWrite (s.sp + 56) 8 = true
      rw [write64_canWrite]
      exact entry.outputWritable
  obtain ⟨ret, level, memory, resume, stack, running, ok, preserved, ambientEq, raw⟩ :=
    SpaceARM64.core_registers (spaceBase base) start callee
  have stable := spacePassive preserved raw ambientEq
  refine ⟨start, ret, ?_, ⟨level, stable⟩, resume, running, stack, ?_, ok,
    preserved 19 (by decide) (by decide), preserved 20 (by decide) (by decide),
    preserved 21 (by decide) (by decide), preserved 22 (by decide) (by decide), rfl, rfl⟩
  · change Retired (program base) s
      [(addr base n, [], []), (addr base (n + 1), [], [(s.sp + 48, 8)]),
       (addr base (n + 2), [], []), (addr base (n + 3), [], []), (addr base (n + 4), [], [])] start
    refine fetchedAt ⟨n, scans_fit scan 0 (by decide)⟩ entry.timerImage entry.running entry.pc
      (instruction0 scan) (by simp [observe, Quic.PTOPeriod.ARM64.observe, entry.pc, n]) (t := t1) (stable := (passivePC _ _).trans (passiveR1 s input)) ?_ ?_
    · simp [Program.evalInst, execInstWithSvc, execLogicalShift, State.readReg, State.readReg64,
        State.writeReg, State.writeReg64, evalLogical, shiftVal, shift64, ptr, t1, State.setPC,
        State.advancePC, entry.pc, addrAfter, input, n]
      exact addrAfter base n
    refine fetchedAt ⟨n + 1, scans_fit scan 1 (by decide)⟩ entry.timerImage entry.running rfl
      (instruction1 scan) rfl (t := t2) (stable := (passivePC _ _).trans (passiveMem t1 m)) ?_ ?_
    · rw [savesIndex base t1 stackAlign entry.indexWritable]
      simp [t1, t2, m, ptr, input, State.setPC, State.setMem, State.advancePC,
        State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, addrAfter]
      exact addrAfter base (n + 1)
    have code : HasImage base m := stableImage entry.timerImage entry.indexTimerCode
    refine fetchedAt ⟨n + 2, scans_fit scan 2 (by decide)⟩ code entry.running rfl
      (instruction2 scan) rfl (t := t3) (stable := (passivePC _ _).trans (passiveR0 t2 (s.sp + 48))) ?_ ?_
    · rw [addrStack]
      simp [t3, t2, t1, State.setPC, State.setMem, State.advancePC,
        State.writeReg64, State.writeReg, addrAfter]
      exact addrAfter base (n + 2)
    refine fetchedAt ⟨n + 3, scans_fit scan 3 (by decide)⟩ code entry.running rfl
      (instruction3 scan) rfl (t := t4) (stable := (passivePC _ _).trans (passiveR1 t3 (s.sp + 56))) ?_ ?_
    · rw [addrStack]
      simp [t4, t3, t2, t1, State.setPC, State.setMem, State.advancePC,
        State.writeReg64, State.writeReg, addrAfter]
      exact addrAfter base (n + 3)
    refine fetchedAt ⟨n + 4, scans_fit scan 4 (by decide)⟩ code entry.running rfl
      (instruction4 scan) rfl (t := start) (stable := (passivePC _ _).trans (passiveR30 t4 (addr base scan.resume))) ?_ (.done _)
    change ((t4.writeReg64 .lr (t4.pc + 4)).setPC (t4.pc + branch scan)) = start
    rw [show t4.pc = addr base (scan.start + 4) from rfl, (invoke scan base).1, (invoke scan base).2]
  · rw [memory]
    change m.write64 (s.sp + 56) (Quic.Space.Registered.result (m.read64 (s.sp + 48))) = lookupMemory s
    rw [word_roundtrip]
    rfl

theorem lookup_equal : LookupExpected := by
  intro scan base s e
  obtain ⟨start, ret, pre, leaf, pc, running, stack, memory, status, conn, index, incumbent,
    extra, _, _⟩ := lookup_pointers_equal scan base s e
  exact ⟨start, ret, pre, leaf, pc, running, stack, memory, status, conn, index, incumbent, extra⟩

end Quic.SetLossTimer.RFC9002.ARM64
