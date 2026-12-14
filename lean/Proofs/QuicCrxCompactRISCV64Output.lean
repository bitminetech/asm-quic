import Proofs.QuicCrxCompactFormat
import Proofs.QuicCrxCompactRISCV64Rewrite

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


open Quic.Reference.CrxCompact Quic.CrxCompact.MemoryAlgebra Quic.CrxCompact.Format
set_option linter.unusedSimpArgs false

theorem copiedIsMid (l : Load .linuxRV) (s : Guest) :
    copiedBlock l s = compactIntermediate (key l s) (liveByte s s.machine) (baseWord l s)
      (takenWord l s) (bodyLength l s) := by
  funext a
  unfold copiedBlock compactIntermediate payloadView copied
  dsimp only
  rw [Nat.add_comm (a - (key l s).block).toNat]
  rfl

theorem decodedList (small : (countWord l s).toNat ≤ 4) :
    (inputState l s).ranges = (List.range (countWord l s).toNat).map
      (rangeAt (liveByte s s.machine) (key l s).space) := by
  change (List.range (min 5 (countWord l s).toNat)).map _ = _
  rw [Nat.min_eq_right (by omega)]
  apply List.map_congr_left
  intro i hi
  have active := List.mem_range.mp hi
  simp [show i < 4 from by omega]

/-- Both the memory value and the branch condition of the final metadata update
    are determined by the original decoded intervals. -/
theorem outputExpected (entry : Entered machine l s) (ctx : Changes l s last)
    (n : Nat) (size : (countWord l s).toNat = n+1) :
    (shouldRetire (key l s).space
      (shiftedView (key l s).space (takenWord l s) n (copiedBlock l s)) ↔
      (inputState l s).taken = (rangeAt (liveByte s s.machine) (key l s).space 0).stop) ∧
    rewriteView (key l s).space (takenWord l s) n (copiedBlock l s) = (result machine l s).2 := by
  let k := key l s
  let m := liveByte s s.machine
  let raw := inputState l s
  let take := takenWord l s
  let origin := baseWord l s
  have g : Geometry .linuxRV (linkedImage .linuxRV) k := entry.2.1
  have writing : status raw = 0 ∧ raw.taken ≠ 0 := ctx.update
  have nCount := size
  have nBound : n < 4 := by have := ctx.small; omega
  have room : take.toNat + bodyLength l s ≤ capacity := by rw [Nat.add_comm]; exact ctx.room
  have lenCap : bodyLength l s ≤ capacity := by omega
  let mid := compactIntermediate k m origin take (bodyLength l s)
  have ranges := decodedList ctx.small
  rw [nCount] at ranges
  change raw.ranges = (List.range (n+1)).map (rangeAt m k.space) at ranges
  have rShape := ranges.trans (rangeInputCons m k.space n)
  have takenNat : raw.taken = take.toNat := rfl
  have baseNat : raw.base = origin.toNat := rfl
  rw [copiedIsMid]
  change (shouldRetire k.space (shiftedView k.space take n mid) ↔ raw.taken =
    (rangeAt m k.space 0).stop) ∧ rewriteView k.space take n mid = (expected m k.space k.block).2
  have good : valid raw = true := by
    cases h : valid raw
    · have err := writing.1
      change status raw = 0 at err
      simp [status, h] at err
    · rfl
  have props := good
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at props
  have first : (rangeAt m k.space 0).start = 0 ∧ take.toNat ≤ (rangeAt m k.space 0).stop := by
    have pref := props.1.2
    have nz : raw.taken ≠ 0 := writing.2
    simp only [contiguousPrefix, rShape, List.head?_cons, Option.any_some, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at pref
    exact takenNat ▸ pref.resolve_left nz
  have tailFacts (i : Nat) (inside : i ≤ n) (later : 0 < i) :
      take.toNat ≤ (rangeAt m k.space i).start ∧
      (rangeAt m k.space i).start < (rangeAt m k.space i).stop := by
    have ord := props.1.1.2
    have widths := props.1.1.1.2
    rw [rShape, List.all_cons, Bool.and_eq_true] at widths
    rw [rShape] at ord
    apply laterRanges first.2 ord widths.2
    refine List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), ?_⟩
    rw [show i-1+1 = i by omega]
  have origLo (i : Nat) (hi : i < 4) : word mid (slotAt k.space i) = word m (slotAt k.space i) := by
    simpa only [offsetZero] using middleSlot g m origin take (bodyLength l s) lenCap i 0 hi (.inl rfl)
  have origHi (i : Nat) (hi : i < 4) : word mid (offset (slotAt k.space i) 8) = word m (offset (slotAt k.space i) 8) :=
    middleSlot g m origin take (bodyLength l s) lenCap i 8 hi (.inr rfl)
  have balance (i : Nat) : (rangeAt m k.space i).start = (word m (slotAt k.space i)).toNat ∧
      (rangeAt m k.space i).stop = (word m (offset (slotAt k.space i) 8)).toNat := by
    constructor
    · rfl
    · simp only [rangeAt, slotAt, offsetAdd]
  have adjust (i : Nat) (within : i < n+1) :
      adjusted k.space take mid i = shifted raw.taken (rangeAt m k.space i) := by
    have hi : i < 4 := by omega
    unfold adjusted shifted
    dsimp only
    rw [origLo i hi, origHi i hi, takenNat, (balance i).1, (balance i).2]
    by_cases z : i = 0
    · subst i
      have zword := (balance 0).1.symm.trans first.1
      have stop := (balance 0).2 ▸ first.2
      simp only [if_true, zword, BitVec.toNat_zero, Nat.zero_sub, BitVec.toNat_sub_of_le stop]
    · have later := tailFacts i (by omega) (Nat.pos_of_ne_zero z)
      rw [(balance i).1, (balance i).2] at later
      simp only [if_neg z, BitVec.toNat_sub_of_le later.1,
        BitVec.toNat_sub_of_le (Nat.le_trans later.1 (Nat.le_of_lt later.2))]
  have rawVals : finalSlots (adjusted k.space take mid) n =
      finalSlots (fun i => shifted raw.taken (rangeAt m k.space i)) n := by
    funext retired
    unfold finalSlots
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    split
    · rename_i h
      have before := (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h : retired = true ∧ i < n).2
      exact adjust _ (by omega)
    · exact adjust _ lt
  have countWord : word mid (offset k.space countOffset) = BitVec.ofNat 64 (n+1) := by
    rw [middleCount g _ _ _ _ lenCap, ← nCount]
    change word m (offset k.space countOffset) = BitVec.ofNat 64 (word m (offset k.space countOffset)).toNat
    rw [BitVec.ofNat_toNat]
    rfl
  have metadata := rewriteMetadata g.spaceValid mid take n nBound countWord
  dsimp only at metadata
  rw [metadata.1, metadata.2, rawVals]
  have takenBound : take.toNat ≤ (word m (offset (slotAt k.space 0) 8)).toNat := (balance 0).2 ▸ first.2
  have retire : (word mid (offset (slotAt k.space 0) 8) - take = 0#64) ↔
      raw.taken = (rangeAt m k.space 0).stop := by
    rw [origHi 0 (by decide), takenNat, (balance 0).2, ← BitVec.toNat_inj,
      BitVec.toNat_sub_of_le takenBound]
    simp only [BitVec.toNat_zero]
    omega
  refine ⟨retire, ?_⟩
  have retd : decide (word mid (offset (slotAt k.space 0) 8) - take = 0#64) =
      decide (raw.taken = (rangeAt m k.space 0).stop) := by
    by_cases h : raw.taken = (rangeAt m k.space 0).stop
    · simp [h, retire.mpr h]
    · have hn : ¬ word mid (offset (slotAt k.space 0) 8) - take = 0#64 := fun yes => h (retire.mp yes)
      rw [decide_eq_false h, decide_eq_false hn]
  have slots := outputSlots raw m k.space n nBound ranges writing.1 writing.2
  dsimp only at slots
  rw [retd, ← slots.1, ← slots.2, expectedView (k := k) (m := m) writing.1 writing.2]
  change _ = formatAfter k (raw.base+raw.taken) (compact raw).2.ranges.length (slotsAfter raw)
    (payloadView m k.block raw.taken (endOf raw.ranges-raw.taken))
  unfold mid compactIntermediate formatAfter
  rw [basePayloadComm g _ _ _ _ room, baseNat, takenNat, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat]
  rfl

end Quic.CrxCompact.RISCV64
