import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddDeterministic

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.CrxTouches.Registered (Chain Obs)

set_option maxHeartbeats 2000000 in
/-- Reaching a disjoint gap preserves the memory and records the original list boundaries. -/
theorem gap_from_entry (base cont : Word) (s : State) (n index : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (count : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 n)
    (countFitsWord : ¬ s.mem.read64 (reg s 1 + 16) < BitVec.ofNat 64 n)
    (earlier : ∀ i < index, let ptr := prefixPointer i (reg s 0 + 8)
      ptr ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      s.mem.canRead (ptr + 8#64) 8 = true ∧ s.mem.read64 (ptr + 8) < s.mem.read64 (reg s 1))
    (gap : let ptr := prefixPointer index (reg s 0 + 8)
      ptr = reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∨
        (s.mem.canRead (ptr + 8) 8 = true ∧ s.mem.canRead ptr 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (ptr + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 ptr))
    : ∃ t trace, Chain (transition base cont) s trace t ∧
      trace.length ≤ 22 + 7 * index ∧ t.pc = base + 160 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = .Running ∧ reg t 0 = reg s 0 ∧ reg t 1 = s.mem.read64 (reg s 1) ∧
      reg t 2 = s.mem.read64 (reg s 1 + 8) ∧ reg t 3 = BitVec.ofNat 64 n ∧
      reg t 4 = prefixPointer index (reg s 0 + 8) ∧
      reg t 5 = reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      reg t 6 = s.mem.read64 (reg s 1 + 16) ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) := by
  have countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 := by
    rwa [count]
  obtain ⟨scan, front, enter, frontLength, scanPC, scanMem, scanSP, scanRun,
    argStart, argStop, scanCount, cursor, upper, cap, regs, _⟩ :=
    enter_scan base cont s image running pc separate headerRead startRead stopRead capRead
      supported countFits ordered
  have scaled : BitVec.ofNat 64 n <<< (4 : Nat) = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq, Nat.mul_comm 16]
  rw [count] at scanCount
  rw [count, scaled] at upper
  have stepsEarlier (i : Nat) (hi : i < index) :
      let p := prefixPointer i (reg scan 4)
      p ≠ reg scan 5 ∧ scan.mem.canRead (p + 8) 8 = true ∧ scan.mem.read64 (p + 8) < reg scan 1 := by
    rw [cursor, upper, scanMem, argStart]
    exact earlier i hi
  have scanApart : ∀ offset ∈ ([56, 60, 64, 68, 72, 76, 80] : List Word), base + offset ≠ cont := by
    intro offset member
    apply separate
    simp at member
    rcases member with h | h | h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨last, middle, skip, middleLength, lastPC, lastMem, lastSP, lastRun, lastPtr, lastRegs, _⟩ :=
    scan_skip_prefix base cont index scan (scanMem.symm ▸ image) scanRun scanPC
      scanApart stepsEarlier
  have same (r : BitVec 5) (h4 : r ≠ 4#5) (h8 : r ≠ 8#5) : reg last r = reg scan r :=
    lastRegs r h4 h8
  have ptr : reg last 4 = prefixPointer index (reg s 0 + 8) := by
    rw [lastPtr, cursor, prefixPointer_add]
  have lastMemory := lastMem.trans scanMem
  have lastUpper := (same 5 (by decide) (by decide)).trans upper
  have lastStart := (same 1 (by decide) (by decide)).trans argStart
  have lastStop := (same 2 (by decide) (by decide)).trans argStop
  have gapLast : reg last 4 = reg last 5 ∨
      (last.mem.canRead (reg last 4 + 8) 8 = true ∧ last.mem.canRead (reg last 4) 8 = true ∧
        (reg last 1).toNat ≤ (last.mem.read64 (reg last 4 + 8)).toNat ∧
        reg last 2 < last.mem.read64 (reg last 4)) := by
    rw [ptr, lastUpper, lastMemory, lastStart, lastStop]
    exact gap
  obtain ⟨atGap, find, throughGap, gapLength, gapPC, gapMem, gapSP, gapRun, gapRegs⟩ :=
    scan_gap_dispatch base cont last (lastMemory.symm ▸ image) lastRun (lastPC.trans scanPC)
      separate gapLast
  have gapMemory := gapMem.trans lastMemory
  have keep (r : BitVec 5) (h4 : r ≠ 4#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) :
      reg atGap r = reg scan r := (gapRegs r h7 h8).trans (same r h4 h8)
  refine ⟨atGap, _, chain_append enter (chain_append skip throughGap), ?_, gapPC, gapMemory,
    gapSP.trans (lastSP.trans scanSP), gapRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, frontLength, middleLength]
    split <;> omega
  · exact (keep 0 (by decide) (by decide) (by decide)).trans (regs _ (Or.inl rfl))
  · exact (keep 1 (by decide) (by decide) (by decide)).trans argStart
  · exact (keep 2 (by decide) (by decide) (by decide)).trans argStop
  · exact (keep 3 (by decide) (by decide) (by decide)).trans scanCount
  · exact (gapRegs 4 (by decide) (by decide)).trans ptr
  · exact (gapRegs 5 (by decide) (by decide)).trans lastUpper
  · exact (keep 6 (by decide) (by decide) (by decide)).trans cap
  · intro r hr
    exact (keep r (by bv_omega) (by bv_omega) (by bv_omega)).trans (regs _ (Or.inr (by bv_omega)))

set_option maxHeartbeats 2000000 in
/-- From the selected slot of a full loss list, widen through its last slot and publish the splice. -/
theorem loss_from_selected (base cont : Word) (s : State) (loan : Region) (first : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 228)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : regionAllows s.mem.canRead loan) (writable : regionAllows s.mem.canWrite loan)
    (fits : 72 ≤ loan.size) (within : first < 4)
    (header : reg s 0 = loan.base) (link : reg s 30 = cont)
    (start : reg s 4 = loan.base + BitVec.ofNat 64 (8 + 16 * first))
    (upper : reg s 5 = loan.base + 72) :
    let slot := RangesRemove.slotAddress loan.base.toNat first
    let dst := RangesRemove.slotAddress loan.base.toNat (first+1)
    let edge := RangesRemove.slotAddress loan.base.toNat 4
    let lastStart := s.mem.read64 (loan.base + 56)
    let lastStop := s.mem.read64 (loan.base + 64)
    let mergedStart := if lastStart < reg s 1 then lastStart else reg s 1
    let mergedStop := if reg s 2 < lastStop then lastStop else reg s 2
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 57 ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofNat (first + 1)
        else if slot ≤ a ∧ a < slot + 8 then
          (EthLib.Base.ByteOrder.toLE 8 mergedStart.toNat).getD (a-slot) 0
        else if slot + 8 ≤ a ∧ a < slot + 16 then
          (EthLib.Base.ByteOrder.toLE 8 mergedStop.toNat).getD (a-slot-8) 0
        else compactBytes (memoryBytes s.mem) dst edge edge a := by
  have low : reg s 5 - 16 = loan.base + 56 := by rw [upper]; bv_omega
  have high : reg s 5 - 8 = loan.base + 64 := by rw [upper]; bv_omega
  have lowRead : s.mem.canRead (reg s 5 - 16) 8 = true := by
    rw [low]
    exact readable 56 8 (by omega)
  have highRead : s.mem.canRead (reg s 5 - 8) 8 = true := by
    rw [high]
    exact readable 64 8 fits
  obtain ⟨u, front, widen, widenLen, widenPC, widenMem, widenSP, widenLive,
    widenedStart, widenedStop, widenedSource, widenedCount, regs⟩ :=
    loss_widen base cont s image running pc separate lowRead highRead
  have kept (r : BitVec 5) (h1 : r ≠ 1#5) (h2 : r ≠ 2#5) (h3 : r ≠ 3#5)
      (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) : reg u r = reg s r := regs r h1 h2 h3 h6 h7 h8
  have uHeader := (kept 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans header
  have uLink := (kept 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans link
  have uSlot := (kept 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start
  have uUpper := (kept 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans upper
  have uLast : reg u 6 = loan.base + 72 := widenedSource.trans upper
  have countEq : reg u 3 = BitVec.ofNat 64 (first + 1) := by
    rw [widenedCount, start, header]
    have values : first = 0 ∨ first = 1 ∨ first = 2 ∨ first = 3 := by omega
    rcases values with h | h | h | h <;> rw [h] <;> bv_omega
  obtain ⟨t, tail, compact, compactLen, ended, status, sp, live, finalRegs, bytes⟩ :=
    compact_finalize base cont u loan first 4 4 (widenMem.symm ▸ image) widenLive widenPC
      separate valid codeValid apart (widenMem.symm ▸ readable) (widenMem.symm ▸ writable)
      fits ⟨within, Nat.le_refl _⟩ uHeader uLink uSlot uUpper uLast
  refine ⟨t, _, chain_append widen compact, ?_, ended, status, sp.trans widenSP, live, ?_, ?_⟩
  · rw [List.length_append, widenLen]
    omega
  · intro r hr
    exact (finalRegs r hr).trans (kept r (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega) (by bv_omega) (by bv_omega))
  · have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (first + 1)).extractLsb' 0 8) =
        UInt8.ofNat (first + 1) := by
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    have mergedStart : reg u 1 = (if s.mem.read64 (loan.base + 56) < reg s 1 then
      s.mem.read64 (loan.base + 56) else reg s 1) := by simpa only [low] using widenedStart
    have mergedStop : reg u 2 = (if reg s 2 < s.mem.read64 (loan.base + 64) then
      s.mem.read64 (loan.base + 64) else reg s 2) := by simpa only [high] using widenedStop
    rw [bytes, countEq, byte, mergedStart, mergedStop, widenMem]

end Quic.RangesAdd.ARM64
