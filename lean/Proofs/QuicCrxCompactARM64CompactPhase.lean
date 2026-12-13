import Proofs.QuicCrxCompactARM64CopyPhase
import Proofs.QuicCrxCompactARM64RetireRanges
import Proofs.QuicCrxCompactARM64Return
import Proofs.QuicCrxCompactARM64ScanReference

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def compactPhaseTrace (k : Public) (taken last firstEnd : Word) (n : Nat) : List Observation :=
  publishCopyTrace k.entry k.space k.block taken.toNat (last.toNat-taken.toNat) ++
    shiftRangesTrace k.entry k.space n ++
    retireRangesTrace k.entry k.space (firstEnd-taken) n ++ returnTrace k.entry .success

private theorem read64Congruent {a b : Memory} {p : Word}
    (h : ∀ j < 8, a.read8 (offset p j) = b.read8 (offset p j)) :
    a.read64 p = b.read64 p := by
  rw [← read64Layout, ← read64Layout]
  unfold word
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by decide), h 1 (by decide),
    h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

theorem headerSlotOutside {os : OS} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (base : Word) {j i : Nat} (hj : j < 4) (hi : i < 16) :
    headerView m k.space base (offset (slotAt k.space j) i) = m (offset (slotAt k.space j) i) := by
  unfold headerView
  rw [encodeWordUnchanged, encodeWordUnchanged] <;> intro x hx <;>
    rw [slotAt, offsetAdd, offsetAdd] <;> apply splitSpaceOffsets geom.spaceValid <;>
    simp only [baseOffset, takenOffset, rangesOffset, spaceSize] <;> omega

theorem payloadSpaceOutside {os : OS} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (taken length : Nat) (room : length ≤ capacity)
    {a : Word} (inside : (spaceLoan k).Contains a) :
    payloadView m k.block taken length a = m a := by
  unfold payloadView
  dsimp only
  split
  · rename_i h
    have addr : a = offset k.block (a-k.block).toNat := by
      unfold offset
      rw [BitVec.ofNat_toNat]
      bv_omega
    have loc := blockContainsOffset geom.blockValid (show (a-k.block).toNat < capacity by omega)
    exact False.elim (geom.separation a inside (addr ▸ loc))
  · rfl

theorem compactPhase {os : OS} {s : State} {k : Public} {n : Nat}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (pc : s.cpu.pc = site k.entry 33) (live : s.cpu.status = .Running)
    (img : Image k.entry s.cpu.mem)
    (away : ∀ i : Fin words.length, site k.entry i.val ≠ k.resume)
    (spaceReg : reg s.cpu 0#5 = k.space) (blockReg : reg s.cpu 1#5 = k.block)
    (link : reg s.cpu 30 = k.resume)
    (spaceRead : s.cpu.mem.canRead k.space spaceSize = true)
    (spaceWrite : s.cpu.mem.canWrite k.space spaceSize = true)
    (blockRead : s.cpu.mem.canRead k.block capacity = true)
    (blockWrite : s.cpu.mem.canWrite k.block capacity = true)
    (takePos : 0 < (reg s.cpu 4#5).toNat)
    (takeEnd : (reg s.cpu 4#5).toNat ≤ (reg s.cpu 5#5).toNat)
    (room : (reg s.cpu 5#5).toNat ≤ capacity)
    (count : (reg s.cpu 2#5).toNat = n+1) (bound : n < 4) :
    let ranges := rangeWords s.cpu.mem k.space
    let taken := reg s.cpu 4#5
    let last := reg s.cpu 5#5
    let first := (ranges 0).2
    ∃ copied t, Chain (step k.entry k.resume) s (compactPhaseTrace k taken last first n) t ∧
      t.cpu.pc = k.resume ∧ t.cpu.status = .Running ∧ reg t.cpu 0#5 = 0 ∧ frame s t ∧
      copied.read8 = headerView (payloadView s.cpu.mem.read8 k.block taken.toNat (last.toNat-taken.toNat))
        k.space (reg s.cpu 3#5 + taken) ∧
      t.cpu.mem = retiredRanges (shiftedRanges copied k.space taken ranges n)
        k.space (first-taken) (adjustedWords ranges taken) n := by
  dsimp only
  let ranges := rangeWords s.cpu.mem k.space
  let taken := reg s.cpu 4#5
  let last := reg s.cpu 5#5
  let length := last.toNat-taken.toNat
  let first := (ranges 0).2
  obtain ⟨a, copyRun, aPC, aLive, aImg, aFrame, aRead, aRegs, aMem⟩ :=
    publishCopy geom pc live img away spaceReg blockReg spaceWrite blockWrite blockRead takePos takeEnd room
  have shape := slotGeometry geom
  have grantsRead (j : Nat) (jBound : j ≤ n) :
      a.cpu.mem.canRead (slotAt k.space j) 8 = true ∧
        a.cpu.mem.canRead (offset (slotAt k.space j) 8) 8 = true := by
    rw [slotAt, offsetAdd]
    constructor <;> apply aRead <;> apply readSubset _ _ _ _ _ _ spaceRead <;>
      unfold rangesOffset spaceSize <;> omega
  have grantsWrite (j : Nat) (jBound : j ≤ n) :
      a.cpu.mem.canWrite (slotAt k.space j) 8 = true ∧
        a.cpu.mem.canWrite (offset (slotAt k.space j) 8) 8 = true := by
    rw [slotAt, offsetAdd, writePermUnchanged aFrame.2.2.1, writePermUnchanged aFrame.2.2.1]
    constructor <;> apply writeSubset _ _ _ _ _ _ spaceWrite <;>
      unfold rangesOffset spaceSize <;> omega
  have same (j i : Nat) (jBound : j ≤ n) (iBound : i < 16) :
      a.cpu.mem.read8 (offset (slotAt k.space j) i) =
        s.cpu.mem.read8 (offset (slotAt k.space j) i) := by
    rw [aMem, headerSlotOutside geom _ _ (by omega) iBound]
    exact payloadSpaceOutside geom _ _ length (by dsimp [length, last]; omega)
      (slotInSpace geom.spaceValid (by omega) iBound)
  have aData (j : Nat) (hi : j ≤ n) :
      a.cpu.mem.read64 (slotAt k.space j) = (ranges j).1 ∧
        a.cpu.mem.read64 (offset (slotAt k.space j) 8) = (ranges j).2 := by
    constructor <;> apply read64Congruent
    · exact fun i ih => same j i hi (by omega)
    · intro i ih
      rw [offsetAdd]
      exact same j (8+i) hi (by omega)
  have aSpace := (aRegs 0#5 (by decide)).trans spaceReg
  have aTaken := aRegs 4#5 (.inr rfl)
  have aCount := (congrArg BitVec.toNat (aRegs 2#5 (by decide))).trans count
  obtain ⟨b, shiftRun, shifted⟩ := shiftRanges shape aPC aLive aImg away aSpace aTaken aCount
    bound grantsRead grantsWrite aData
  have bSpace := (shifted.preserved 0#5 (by decide)).trans aSpace
  have bCount := (congrArg BitVec.toNat (shifted.preserved 2#5 (by decide))).trans aCount
  have bData (j : Nat) (hi : j ≤ n) :
      b.cpu.mem.read64 (slotAt k.space j) = (adjustedWords ranges taken j).1 ∧
        b.cpu.mem.read64 (offset (slotAt k.space j) 8) = (adjustedWords ranges taken j).2 := by
    rw [shifted.memory]
    exact shiftedRangesWords shape bound j hi
  have bFirst : firstEndWord b = first-taken := by
    change b.cpu.mem.read64 (offset (reg b.cpu 0#5) 432) = _
    rw [bSpace]
    simpa only [slotAt, offsetAdd, rangesOffset, adjustedWords] using (bData 0 (by omega)).2
  have countWrite : b.cpu.mem.canWrite (offset k.space countOffset) 8 = true := by
    rw [writePermUnchanged shifted.permissions, writePermUnchanged aFrame.2.2.1]
    exact writeSubset _ _ _ _ _ (by decide) spaceWrite
  have countCode (i j : Nat) (hi : i < 8) (hj : j < 288) :
      offset (offset k.space countOffset) i ≠ offset k.entry j := by
    intro eq
    rw [offsetAdd] at eq
    have loc := spaceContainsOffset geom.spaceValid (i := countOffset+i)
      (by unfold countOffset spaceSize; omega)
    let code := codeLoan (linkedImage os.profile) k
    have grant : code ∈ reads os.profile (linkedImage os.profile) k := by simp [code, reads]
    have size : code.size = 288 := by cases os <;> rfl
    have atCode := fitContains (offsetFits code (geom.readValid code grant) j 1
      (by omega) (by decide) .fetch)
    exact geom.spaceReadSeparate code grant _ loc (eq ▸ atCode)
  have countSlots (j x y : Nat) (hj : j ≤ n) (hx : x < 16) (hy : y < 8) :
      offset (slotAt k.space j) x ≠ offset (offset k.space countOffset) y := by
    rw [slotAt, offsetAdd, offsetAdd]
    apply splitSpaceOffsets geom.spaceValid <;> simp only [rangesOffset, countOffset, spaceSize] <;> omega
  obtain ⟨c, retireRun, retired⟩ := retireRanges shape shifted.pc shifted.live shifted.image away bSpace
    bCount bFirst bound countWrite countCode countSlots
    (fun j h => ⟨shifted.readGrants _ _ (grantsRead j h).1, shifted.readGrants _ _ (grantsRead j h).2⟩)
    (fun j h => ⟨(writePermUnchanged shifted.permissions _ _).trans (grantsWrite j h).1,
      (writePermUnchanged shifted.permissions _ _).trans (grantsWrite j h).2⟩) bData
  have frameB := frameTrans aFrame ⟨shifted.saved, shifted.shell, shifted.permissions, shifted.outside⟩
  have frameC := frameTrans frameB ⟨retired.saved, retired.shell, retired.permissions, retired.outside⟩
  obtain ⟨ret, pc, live, result, mem, frameD⟩ := returnStep .success retired.pc retired.live retired.image
    away ((frameReg frameC 30#5 (by decide)).trans link)
  refine ⟨a.cpu.mem, returned k.resume .success c, ?_, pc, live, result,
    frameTrans frameC frameD, aMem, ?_⟩
  · exact chainAppend (chainAppend (chainAppend copyRun shiftRun) retireRun) ret
  · rw [mem, retired.memory, shifted.memory]

end Quic.CrxCompact.ARM64
