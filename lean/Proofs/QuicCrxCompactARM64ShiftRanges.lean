import Proofs.QuicCrxCompactARM64SlotMemory
import Proofs.QuicCrxCompactARM64Frame

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def shiftRangesTrace (base space : Word) (n : Nat) : List Observation :=
  shiftFirstTrace base (slotAt space 0) ++ shiftTailTrace base (slotAt space) 0 n

def shiftedRanges (m : Memory) (space taken : Word) (ranges : Nat → Word × Word) (n : Nat) : Memory :=
  let slot := slotAt space
  shiftedTail slot ranges taken (storeRange m (slot 0) 0 ((ranges 0).2-taken)) 0 n

theorem shiftRanges {base stop space taken : Word} {s : State} {ranges : Nat → Word × Word} {n : Nat}
    (geometry : SlotGeometry base (slotAt space))
    (pc : s.cpu.pc = site base 44) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (spaceReg : reg s.cpu 0#5 = space) (takeReg : reg s.cpu 4#5 = taken)
    (countReg : (reg s.cpu 2#5).toNat = n+1) (bound : n < 4)
    (read : ∀ j ≤ n, s.cpu.mem.canRead (slotAt space j) 8 = true ∧
      s.cpu.mem.canRead (offset (slotAt space j) 8) 8 = true)
    (write : ∀ j ≤ n, s.cpu.mem.canWrite (slotAt space j) 8 = true ∧
      s.cpu.mem.canWrite (offset (slotAt space j) 8) 8 = true)
    (data : ∀ j ≤ n, s.cpu.mem.read64 (slotAt space j) = (ranges j).1 ∧
      s.cpu.mem.read64 (offset (slotAt space j) 8) = (ranges j).2) :
    ∃ t, Chain (step base stop) s (shiftRangesTrace base space n) t ∧
      ShiftResult base (shiftedRanges s.cpu.mem space taken ranges n) s t := by
  let a := shiftedFirst base s
  let slot := slotAt space
  let y := (ranges 0).2 - taken
  have address : firstRangeAddress s = slot 0 := by
    change offset (reg s.cpu 0#5) rangesOffset = _
    rw [spaceReg]
    rfl
  have rd := read 0 (by omega)
  have wr := write 0 (by omega)
  have first := shiftFirstRange pc live img away (by rw [address]; exact rd.2)
    (by rw [address]; exact wr.1) (by rw [address]; exact wr.2)
  have aMem : a.cpu.mem = storeRange s.cpu.mem (slot 0) 0 y := by
    unfold a shiftedFirst y
    rw [address]
    change storeRange s.cpu.mem (slotAt space 0) 0
      (s.cpu.mem.read64 (offset (slotAt space 0) 8) - reg s.cpu 4#5) = _
    rw [(data 0 (by omega)).2, takeReg]
  have permission : a.cpu.mem.perm = s.cpu.mem.perm := by rw [aMem, rangePerm]
  have preserved (r : BitVec 5) (keep : r.toNat < 6 ∨ 9 < r.toNat) :
      reg a.cpu r = reg s.cpu r := by
    have n6 : r ≠ 6#5 := by rintro rfl; simp at keep
    have n8 : r ≠ 8#5 := by rintro rfl; simp at keep
    have n9 : r ≠ 9#5 := by rintro rfl; simp at keep
    simp [a, shiftedFirst, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, n6, n8, n9]
  have aImage : Image base a.cpu.mem := by
    rw [aMem]
    exact storeRangeImage img (fun j k hj hk => geometry.codeApart 0 j k (by decide) hj hk) _ _
  have aRead (q : Word) (n : Nat) (grant : s.cpu.mem.canRead q n = true) :
      a.cpu.mem.canRead q n = true := by
    rw [aMem]
    exact rangeReadPreserved _ _ _ _ _ _ grant
  have aCount : (reg a.cpu 8#5).toNat = n+1 := by
    simpa [a, shiftedFirst, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using countReg
  have aSlot : reg a.cpu 6#5 = slot 0 := by
    simpa [a, shiftedFirst, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using address
  have aLoan : ShiftLoan base slot ranges taken 0 n a := by
    refine ⟨rfl, live, aImage, aCount, aSlot, (preserved 4#5 (by decide)).trans takeReg,
      (by simpa using bound), ?_, ?_, ?_⟩
    · intro j lo hi
      have can := read j (by omega)
      exact ⟨aRead _ _ can.1, aRead _ _ can.2⟩
    · intro j lo hi
      rw [writePermUnchanged permission, writePermUnchanged permission]
      exact write j (by omega)
    · intro j lo hi
      rw [aMem]
      have diff : ∀ u v, u < 16 → v < 16 → offset (slot j) u ≠ offset (slot 0) v :=
        fun u v hu hv => geometry.separate j 0 u v (by omega) (by decide) (by omega) hu hv
      obtain ⟨c0,c1⟩ := rangeWordsOutside s.cpu.mem (slot 0) (slot j) 0 y diff
      rw [c0,c1]
      exact data j (by omega)
  obtain ⟨t, tail, result⟩ := shiftTailLoop geometry aLoan away
  refine ⟨t, ?_, result.pc, ?_, ?_, ?_, result.permissions.trans permission, ?_,
    (fun q n h => result.readGrants q n (aRead q n h)), result.image, result.outside, result.live⟩
  · simpa [shiftRangesTrace, address] using chainAppend first tail
  · simpa [shiftedRanges, aMem, y, slot] using result.memory
  · intro r h
    exact (result.preserved r h).trans (preserved r h)
  · have shell := congrArg (fun cpu : CPU =>
      {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem}) result.shell
    exact shell.trans (by cases s; rfl)
  · intro r h
    have n6 : r ≠ 6#5 := by rintro rfl; contradiction
    have n8 : r ≠ 8#5 := by rintro rfl; contradiction
    have n9 : r ≠ 9#5 := by rintro rfl; contradiction
    rw [result.saved r h]
    simp [a, shiftedFirst, State.setPC, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, n6, n8, n9]

theorem shiftedRangesWords {base space taken : Word} {m : Memory} {ranges : Nat → Word × Word} {n : Nat}
    (geometry : SlotGeometry base (slotAt space)) (bound : n < 4) (j : Nat) (active : j ≤ n) :
    let after := shiftedRanges m space taken ranges n
    after.read64 (slotAt space j) = (if j = 0 then 0 else (ranges j).1-taken) ∧
    after.read64 (offset (slotAt space j) 8) = (ranges j).2-taken := by
  unfold shiftedRanges
  have result := shiftedTailPick geometry (storeRange m (slotAt space 0) 0 ((ranges 0).2-taken))
    0 n j (by omega) (by omega) (taken := taken) (ranges := ranges)
  dsimp only at result ⊢
  by_cases first : j = 0
  · subst j
    simp only [Nat.lt_irrefl, false_and, if_false] at result
    rw [result.1, result.2]
    exact storeRangeWords _ _ _ _
  · have pos : 0 < j := Nat.zero_lt_of_ne_zero first
    rw [if_pos ⟨pos, by omega⟩] at result
    simpa [first] using result

end Quic.CrxCompact.ARM64
