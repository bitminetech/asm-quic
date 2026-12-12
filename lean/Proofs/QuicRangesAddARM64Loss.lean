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

end Quic.RangesAdd.ARM64
