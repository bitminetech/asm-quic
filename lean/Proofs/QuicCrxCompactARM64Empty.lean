import Proofs.QuicCrxCompactARM64ValidateHead
import Proofs.QuicCrxCompactARM64Return

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem bodyAway {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) : ∀ i : Fin words.length, site l.actualEntry i.val ≠ resume l := by
  intro i same
  have g := entry.2.1
  apply g.resumeSeparate
  change (codeLoan (linkedImage os.profile) (key l s)).Contains (resume l)
  rw [← same]
  have valid := g.readValid (codeLoan (linkedImage os.profile) (key l s)) (by simp [reads, machine])
  have size : (codeLoan (linkedImage os.profile) (key l s)).size = 288 := by cases os <;> rfl
  have bound : i.val < 72 := i.isLt
  exact fitContains (offsetFits _ valid (4 * i.val) 4 (by omega) (by decide) .fetch)

private def emptyPath (origin taken : Word) : ReturnPath :=
  if taken ≠ 0#64 ∨ Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat
  then .malformed else .success

theorem emptyCountReturn {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s)
    (empty : s.cpu.mem.read64 (offset (reg s.cpu 0#5) countOffset) = 0#64) :
    ∃ trace t, Chain ((machine os).step l) s trace t ∧
      (machine os).complete l t ∧ ((machine os).status t, (machine os).byte t) = result (machine os) l s ∧
      trace.length ≤ 17 := by
  let base := l.actualEntry
  let mid := loadedHeader base s
  have start : s.cpu.pc = site base 0 := by simpa [base, site] using entry.1.pc
  have mpc : mid.cpu.pc = site base 24 := by simp [mid, loadedHeader, State.setPC, empty]
  have h0 := readHeader start entry.1.live entry.1.image (bodyAway entry) entry.1.spaceRead
    (by rw [empty]; decide)
  have unchanged : mid.cpu.mem = s.cpu.mem := rfl
  have mlink : reg mid.cpu 30#5 = resume l := by
    simpa [mid, loadedHeader, empty, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write] using entry.1.link
  let origin := s.cpu.mem.read64 (offset (reg s.cpu 0#5) baseOffset)
  let taken := s.cpu.mem.read64 (offset (reg s.cpu 0#5) takenOffset)
  let path := emptyPath origin taken
  have takenZero : taken.toNat = 0 ↔ taken = 0#64 := by
    constructor
    · exact fun h => BitVec.eq_of_toNat_eq h
    · intro h
      rw [h]
      rfl
  have takenPos : 0 < taken.toNat ↔ taken ≠ 0#64 := by
    exact Nat.pos_iff_ne_zero.trans (not_congr takenZero)
  have baseReg : reg mid.cpu 3#5 = origin := by
    simp [mid, loadedHeader, origin, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  have takenReg : reg mid.cpu 4#5 = taken := by
    simp [mid, loadedHeader, taken, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  have endReg : reg mid.cpu 5#5 = 0#64 := by
    simp [mid, loadedHeader, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  obtain ⟨final, h1, fpc, fmem, flive, _, _, fregs⟩ :=
    validateTail mpc entry.1.live entry.1.image (bodyAway entry)
  have endPC : final.cpu.pc = site base path.index := by
    rw [fpc, checkTailReference, baseReg, takenReg, endReg]
    by_cases zero : taken = 0#64 <;> by_cases large : Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat <;>
      simp [path, emptyPath, ReturnPath.index, zero, large, takenPos]
  have fLink : reg final.cpu 30#5 = resume l := by
    change final.cpu.regs.read 30#5 = _
    rw [fregs 30#5 (by decide)]
    exact mlink
  have image : Image base final.cpu.mem := by rw [fmem, unchanged]; exact entry.1.image
  obtain ⟨h2, hpc, _, hstatus, hmem, _⟩ :=
    returnStep path endPC (flive.trans entry.1.live) image (bodyAway entry) fLink
  refine ⟨_, _, chainAppend h0 (chainAppend h1 h2), hpc, ?_, ?_⟩
  · have same : (returned (resume l) path final).cpu.mem = s.cpu.mem := hmem.trans (fmem.trans unchanged)
    change (reg (returned (resume l) path final).cpu 0, (returned (resume l) path final).cpu.mem.read8)
      = expected s.cpu.mem.read8 (reg s.cpu 0) (reg s.cpu 1)
    rw [hstatus, same]
    generalize equalInput : decode s.cpu.mem.read8 (reg s.cpu 0) (reg s.cpu 1) = input
    have values :
        input.base = origin.toNat ∧ input.taken = taken.toNat ∧ input.ranges = [] := by
      rw [← equalInput]
      simp [decode, read64Layout, origin, taken, empty]
    have eqPath : path.status = BitVec.ofNat 64 (Quic.Reference.CrxCompact.status input) := by
      rcases values with ⟨baseV, takenV, rangesV⟩
      unfold path emptyPath Quic.Reference.CrxCompact.status Quic.Reference.CrxCompact.valid
      simp [Quic.Reference.CrxCompact.contiguousPrefix, Quic.Reference.CrxCompact.endOf,
        Quic.Reference.CrxCompact.separated, baseV, takenV, rangesV]
      by_cases zero : taken = 0#64 <;> by_cases large : Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat <;>
        simp [zero, large, ReturnPath.status, takenZero]
    unfold expected
    rw [equalInput]
    have triv :
        Quic.Reference.CrxCompact.status input ≠ 0 ∨ input.taken = 0 := by
      by_cases zero : input.taken = 0
      · exact Or.inr zero
      · left
        simp [Quic.Reference.CrxCompact.status, Quic.Reference.CrxCompact.valid,
          Quic.Reference.CrxCompact.contiguousPrefix, zero, values.2.2]
    rcases triv with bad | zero
    · simp [invalidRollback input bad, bad, eqPath]
    · simp [untakenRollback input zero, zero, eqPath]
  · simp only [List.length_append, headerTrace, List.length_cons, List.length_nil, returnTrace,
      tailTrace, List.length_map, List.length_range]
    have total : (checkedTail mid.cpu).1 ≤ 33 := by
      unfold checkedTail tailPlan
      repeat first | split | omega
    omega

end Quic.CrxCompact.ARM64
