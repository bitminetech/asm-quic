import Proofs.QuicCrxCompactARM64ShiftRanges

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def adjustedWords (ranges : Nat → Word × Word) (taken : Word) (i : Nat) : Word × Word :=
  (if i = 0 then 0 else (ranges i).1-taken, (ranges i).2-taken)

def retireRangesTrace (base space firstEnd : Word) (n : Nat) : List Observation :=
  retireTrace base space (decide (firstEnd = 0#64)) ++
    if firstEnd = 0#64 then slideTailTrace base (slotAt space) 0 n else []

def retiredRanges (m : Memory) (space firstEnd : Word) (ranges : Nat → Word × Word) (n : Nat) : Memory :=
  if firstEnd = 0#64 then
    slidTail (slotAt space) ranges (m.write64 (offset space countOffset) (BitVec.ofNat 64 n)) 0 n
  else m

theorem retireRanges {base stop space firstEnd : Word} {s : State} {ranges : Nat → Word × Word} {n : Nat}
    (geometry : SlotGeometry base (slotAt space))
    (pc : s.cpu.pc = site base 56) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (spaceReg : reg s.cpu 0#5 = space) (countReg : (reg s.cpu 2#5).toNat = n+1)
    (first : firstEndWord s = firstEnd) (bound : n < 4)
    (countWrite : s.cpu.mem.canWrite (offset space countOffset) 8 = true)
    (countCode : ∀ i j, i < 8 → j < 288 → offset (offset space countOffset) i ≠ offset base j)
    (countSlots : ∀ i x y, i ≤ n → x < 16 → y < 8 →
      offset (slotAt space i) x ≠ offset (offset space countOffset) y)
    (read : ∀ j ≤ n, s.cpu.mem.canRead (slotAt space j) 8 = true ∧
      s.cpu.mem.canRead (offset (slotAt space j) 8) 8 = true)
    (write : ∀ j ≤ n, s.cpu.mem.canWrite (slotAt space j) 8 = true ∧
      s.cpu.mem.canWrite (offset (slotAt space j) 8) 8 = true)
    (data : ∀ j ≤ n, s.cpu.mem.read64 (slotAt space j) = (ranges j).1 ∧
      s.cpu.mem.read64 (offset (slotAt space j) 8) = (ranges j).2) :
    ∃ t, Chain (step base stop) s (retireRangesTrace base space firstEnd n) t ∧
      SlideResult base (retiredRanges s.cpu.mem space firstEnd ranges n) s t := by
  let a := retiredCount base s
  have readFirst : s.cpu.mem.canRead (offset (reg s.cpu 0) 432) 8 = true := by
    change s.cpu.mem.canRead (offset (reg s.cpu 0#5) 432) 8 = true
    rw [spaceReg]
    simpa only [slotAt, offsetAdd, rangesOffset] using (read 0 (by omega)).2
  have head := retireEntry pc live img away readFirst
    (by change s.cpu.mem.canWrite (offset (reg s.cpu 0#5) countOffset) 8 = true; rw [spaceReg]; exact countWrite)
    (by intro i j hi hj; change offset (offset (reg s.cpu 0#5) countOffset) i ≠ _; rw [spaceReg];
        exact countCode i j hi hj)
  have countEq : reg s.cpu 2#5 - 1 = BitVec.ofNat 64 n := by
    have val : 1 ≤ (reg s.cpu 2#5).toNat := by omega
    change reg s.cpu 2#5 - 1#64 = _
    rw [checkedWordSub (reg s.cpu 2#5) 1#64 val, countReg]
    congr 1
  by_cases empty : firstEnd = 0#64
  · have aMem : a.cpu.mem = s.cpu.mem.write64 (offset space countOffset) (BitVec.ofNat 64 n) := by
      simp only [a, retiredCount, first, empty, ne_eq]
      change s.cpu.mem.write64 (offset (reg s.cpu 0#5) countOffset) (reg s.cpu 2#5-1) = _
      rw [spaceReg, countEq]
    have aPC : a.cpu.pc = site base 61 := by simp [a, retiredCount, first, empty, State.setPC]
    have aLive : a.cpu.status = .Running := by
      simpa [a, retiredCount, first, empty, State.setPC, State.setMem, State.writeReg64] using live
    have aImg : Image base a.cpu.mem := by
      rw [aMem]
      exact write64Image img countCode _
    have aCount : (reg a.cpu 2#5).toNat = n := by
      have nEq : reg a.cpu 2#5 = reg s.cpu 2#5 - 1 := by
        simp [a, retiredCount, first, empty, State.setPC, State.setMem,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      rw [nEq,countEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have cursor : reg a.cpu 6#5 = slotAt space 0 := by
      simp [a, retiredCount, first, empty, firstRangeAddress, State.setPC, State.setMem,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, slotAt, spaceReg]
    have perms : a.cpu.mem.perm = s.cpu.mem.perm := by rw [aMem, write64PermUnchanged]
    have aLoan : SlideLoan base (slotAt space) ranges 0 n a := by
      refine ⟨aPC,aLive,aImg,aCount,cursor,(by simpa using bound),?_,?_,?_⟩
      · intro j lo hi
        rw [aMem]
        have grant := read j (by omega)
        exact ⟨wordReadPermPreserved _ _ _ _ _ grant.1, wordReadPermPreserved _ _ _ _ _ grant.2⟩
      · intro j lo hi
        rw [writePermUnchanged perms, writePermUnchanged perms]
        exact write j (by omega)
      · intro j lo hi
        rw [aMem, read64Unchanged, read64Unchanged]
        · exact data j (by omega)
        · intro x y hx hy
          rw [offsetAdd]
          exact countSlots j (8+x) y (by omega) (by omega) hy
        · intro x y hx hy
          exact countSlots j x y (by omega) (by omega) hy
    obtain ⟨t, tail, finish⟩ := slideLoop geometry aLoan away
    refine ⟨t, ?_, finish.pc, ?_, ?_, ?_, finish.permissions.trans perms, finish.image, ?_, finish.live⟩
    · have run := chainAppend head tail
      change Chain (step base stop) s (retireTrace base (reg s.cpu 0#5) (decide (firstEndWord s = 0)) ++ _) t at run
      simpa [retireRangesTrace, first, empty, spaceReg] using run
    · simpa [retiredRanges, empty, aMem] using finish.memory
    · intro r h
      have ne2 : r ≠ 2#5 := by rintro rfl; contradiction
      have ne6 : r ≠ 6#5 := by rintro rfl; contradiction
      have ne9 : r ≠ 9#5 := by rintro rfl; contradiction
      rw [finish.saved r h]
      simp [a, retiredCount, first, empty, State.setPC, State.setMem, State.writeReg64,
        RegFile.read, RegFile.write, ne2, ne6, ne9]
    · have eq := congrArg (fun cpu : CPU =>
        {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem}) finish.shell
      exact eq.trans (by simp [a, retiredCount, first, empty, State.setPC, State.setMem, State.writeReg64])
    · simpa [a, retiredCount, first, empty] using finish.outside
  · have aMem : a.cpu.mem = s.cpu.mem := by
      simp [a, retiredCount, first, empty, State.setPC, State.writeReg64]
    refine ⟨a, ?_, ?_, ?_, ?_, ?_, congrArg Memory.perm aMem, ?_, ?_, ?_⟩
    · change Chain (step base stop) s (retireTrace base (reg s.cpu 0#5) (decide (firstEndWord s = 0))) a at head
      simpa [retireRangesTrace, first, empty, spaceReg] using head
    · simp [a, retiredCount, first, empty, State.setPC]
    · simpa [retiredRanges, empty] using aMem
    · intro r keep
      have ne9 : r ≠ 9#5 := by rintro rfl; contradiction
      simp [a, retiredCount, first, empty, State.setPC, State.writeReg64, RegFile.read, RegFile.write, ne9]
    · simp [a, retiredCount, first, empty, State.setPC, State.writeReg64]
    · rw [aMem]
      exact img
    · simp [a, retiredCount, first, empty]
    · simpa [a, retiredCount, first, empty, State.setPC, State.writeReg64] using live

end Quic.CrxCompact.ARM64
