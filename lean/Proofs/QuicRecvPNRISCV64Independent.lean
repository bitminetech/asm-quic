import Proofs.QuicRecvPNRISCV64Safety

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Linked (addr)

private theorem rangeImagesAgree (m m' : ByteMemory) (space a : Nat) (old new : List Range)
    (enc : Encodes m space old) (enc' : Encodes m' space old)
    (field : countAt space a ∨ slotsAt space (max old.length new.length) a) :
    rangeImage m space new a = rangeImage m' space new a := by
  unfold rangeImage
  split
  · rfl
  · rename_i notCount
    split
    · rfl
    · rename_i noNew
      have prev : slotsAt space old.length a := by
        rcases field with count | slots
        · exact False.elim (notCount count)
        unfold slotsAt at slots noNew ⊢
        have outsideNew := fun h => noNew ⟨slots.1, h⟩
        unfold slotAddress rangesOffset at *
        omega
      have x := congrFun enc a
      have y := congrFun enc' a
      rw [rangeImage, if_neg notCount, dif_pos prev] at x y
      exact x.symm.trans y

private theorem countContains {l : Load .linuxRV} {s : Guest}
    (loaded : Loaded l s) {a : Address} (inside : (countRegion s.layout).Contains a) :
    countAt s.layout.space.base.toNat a.toNat := by
  have valid := spaceSizeBound loaded
  change s.layout.space.base.toNat + 496 ≤ 2^64 at valid
  have p := addrNat s.layout.space.base 72 (by omega)
  change (addr s.layout.space.base 72).toNat = s.layout.space.base.toNat + 72 at p
  change (addr s.layout.space.base 72).toNat ≤ a.toNat ∧
    a.toNat < (addr s.layout.space.base 72).toNat + 8 at inside
  rw [p] at inside
  exact inside

private theorem rangesContain {l : Load .linuxRV} {s : Guest}
    (loaded : Loaded l s) {a : Address} {n : Nat} (inside : (rangeRegion s.layout n).Contains a) :
    slotsAt s.layout.space.base.toNat n a.toNat := by
  have valid := spaceSizeBound loaded
  change s.layout.space.base.toNat + 496 ≤ 2^64 at valid
  have p := addrNat s.layout.space.base 80 (by omega)
  change (addr s.layout.space.base 80).toNat = s.layout.space.base.toNat + 80 at p
  change (addr s.layout.space.base 80).toNat ≤ a.toNat ∧
    a.toNat < (addr s.layout.space.base 80).toNat + 16*n at inside
  rw [p] at inside
  exact inside

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private theorem writeLocated {l : Load .linuxRV} {g : Guest} {es : List Access} {a : Address}
    {publish mutate : Bool} {slots : Nat} (all : Scope l g publish mutate slots es)
    (touched : WrittenBy es a) (outside : ¬ (localStack .linuxRV g.stack).Contains a) :
    (publish = true ∧ g.layout.seenRegion.Contains a) ∨
    (mutate = true ∧ ((countRegion g.layout).Contains a ∨ (rangeRegion g.layout slots).Contains a)) := by
  obtain ⟨event, member, x, n, write, inside⟩ := touched
  have fits := (all event member).2.2
  rw [write] at fits
  change _ ∨ _ ∨ _ at fits
  have subset (r : Region) (fit : Fits r x n) : r.Contains a :=
    ⟨Nat.le_trans fit.1 inside.1, Nat.lt_of_lt_of_le inside.2 fit.2⟩
  rcases fits with stack | ⟨publishes, seen⟩ | ⟨mutates, count | ranges⟩
  · exact False.elim (outside (subset _ stack))
  · exact Or.inl ⟨publishes, subset _ seen⟩
  · exact Or.inr ⟨mutates, Or.inl (subset _ count)⟩
  · exact Or.inr ⟨mutates, Or.inr (subset _ ranges)⟩

private theorem selectedSlots (g : Guest) (h : ActionBound g (bodyAction g)) :
    writeSlots g (bodyAction g) ≤ max (machineRanges g).length (selectedRanges g (bodyAction g)).length := by
  generalize actionEq : bodyAction g = u at h ⊢
  cases u with
  | insert i =>
    rw [writeSlots, ← rangesLength g]
    change min ((machineRanges g).length+1) capacity ≤
      max (machineRanges g).length (insertRanges (machineRanges g) i (machinePacket g).toNat).length
    rw [insertRangesLength _ _ _ ((rangesLength g).symm ▸ h)]
    exact Nat.le_max_right _ _
  | duplicate | raise | lower | bridge =>
    change (machineCount g).toNat ≤ max (machineRanges g).length _
    rw [← rangesLength g]
    exact Nat.le_max_left _ _

theorem executionIndependent : Independent model := by
  intro l l' g g' es es' cs cs' t t' loaded loaded' run run' keyEq
  have same := comparison loaded loaded' keyEq
  refine ⟨by rw [executionStatus loaded run, executionStatus loaded' run', same.count], ?_⟩
  intro a touched outside
  have outside' : ¬ (localStack .linuxRV g'.stack).Contains a := same.stack ▸ outside
  have ref := executionRefines l g es cs t loaded run a outside
  have ref' := executionRefines l' g' es' cs' t' loaded' run' a outside'
  change model.byte t a = model.byte t' a
  rw [ref, ref']
  change (memoryAfter (entryBytes g) g.layout.space.base.toNat g.layout.seen.base.toNat (outcome model g) a.toNat).toBitVec =
    (memoryAfter (entryBytes g') g'.layout.space.base.toNat g'.layout.seen.base.toNat (outcome model g') a.toNat).toBitVec
  rw [(modelRun loaded run).1] at touched
  have wrote := writeLocated (receiverScope loaded) touched outside
  by_cases legal : (machineCount g).toNat ≤ 12
  · have legal' : (machineCount g').toNat ≤ 12 := same.count ▸ legal
    have yes : legalCount g = true := by simp [legalCount,legal]
    simp only [yes,if_true,Bool.true_and] at wrote
    have action := publicAction loaded loaded' same legal
    have newRanges : selectedRanges g (bodyAction g) = selectedRanges g' (bodyAction g) := by
      simp only [selectedRanges, same.pn, same.ranges legal]
    rw [recordedOutcome loaded legal, recordedOutcome loaded' legal',
      ← action, ← same.space, ← same.seen, ← newRanges, ← same.ranges legal]
    cases dup : seenAction (bodyAction g)
    · simp only [Bool.false_eq_true, if_false, rangeImageSpec]
      split
      · rfl
      · rename_i noSeen
        have field : countAt g.layout.space.base.toNat a.toNat ∨
            slotsAt g.layout.space.base.toNat (max (machineRanges g).length (selectedRanges g (bodyAction g)).length) a.toNat := by
          rcases wrote with ⟨_,seen⟩ | ⟨_,ct | ranges⟩
          · exact False.elim (noSeen seen)
          · exact Or.inl (countContains loaded ct)
          · have r := rangesContain loaded ranges
            exact Or.inr ⟨r.1,Nat.lt_of_lt_of_le r.2 (by
              unfold slotAddress
              have le := selectedSlots g ((modelRun loaded run).2.2.2.2.2.validAction yes)
              omega)⟩
        have enc := originalEncoding loaded' legal'
        rw [← same.space, ← same.ranges legal] at enc
        rw [rangeImagesAgree _ _ _ _ _ _ (originalEncoding loaded legal) enc field]
    · rw [dup] at wrote
      simp only [Bool.not_true, Bool.false_eq_true, false_and, or_false,true_and] at wrote
      change g.layout.seen.base.toNat ≤ a.toNat ∧ a.toNat < g.layout.seen.base.toNat + 8 at wrote
      simp [memoryAfter,wrote]
  · have no : legalCount g = false := by simp [legalCount,legal]
    simp [no] at wrote

end Quic.RecvPN.RISCV64
