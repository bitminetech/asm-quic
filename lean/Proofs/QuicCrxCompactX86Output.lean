import Proofs.QuicCrxCompactX86Metadata
import Proofs.QuicCrxCompactX86Run

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.CrxCompact.MemoryAlgebra
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def slotsAfter (input : Quic.Reference.CrxCompact.State) : List Range :=
  let output := (compact input).2.ranges
  output ++ if output.length < input.ranges.length then
    [(input.ranges.getLast?.map (shifted input.taken)).getD ⟨0,0⟩] else []

def formatAfter (k : Public) (base count : Nat) (slots : List Range) (m : Bytes) : Bytes :=
  rangedSlots k.space (encodeWord (headerView m k.space (BitVec.ofNat 64 base))
    (offset k.space countOffset) (BitVec.ofNat 64 count)) 0 slots

theorem expectedStatus (m : Bytes) (space block : Word) :
    (expected m space block).1 = BitVec.ofNat 64 (status (Quic.CrxCompact.decode m space block)) := by
  by_cases valid : status (Quic.CrxCompact.decode m space block) = 0
  · by_cases zero : (Quic.CrxCompact.decode m space block).taken = 0 <;> simp [expected, compact, valid, zero]
  · simp [expected, compact, valid]

theorem expectedView {k : Public} {m : Bytes}
    (good : status (Quic.CrxCompact.decode m k.space k.block) = 0)
    (take : (Quic.CrxCompact.decode m k.space k.block).taken ≠ 0) :
    let s := Quic.CrxCompact.decode m k.space k.block
    (expected m k.space k.block).2 =
      formatAfter k (s.base+s.taken) (compact s).2.ranges.length (slotsAfter s)
        (payloadView m k.block s.taken (endOf s.ranges-s.taken)) := by
  let s := Quic.CrxCompact.decode m k.space k.block
  change (expected m k.space k.block).2 =
    formatAfter k (s.base+s.taken) (compact s).2.ranges.length (slotsAfter s)
      (payloadView m k.block s.taken (endOf s.ranges-s.taken))
  have good' : status s = 0 := good
  have take' : s.taken ≠ 0 := take
  have run : (compact s).1 = 0 := by simp [compact, good', take']
  have base : (compact s).2.base = s.base + s.taken := by simp [compact, good', take']
  have payload : (fun a => if (a-k.block).toNat < endOf s.ranges-s.taken then
        ((compact s).2.block (a-k.block).toNat).toBitVec else m a) =
        payloadView m k.block s.taken (endOf s.ranges-s.taken) := by
    funext a
    unfold payloadView
    dsimp only
    have early : (status s ≠ 0 || s.taken == 0) = false := by simp [good', take']
    simp only [compact, early, Bool.false_eq_true, if_false]
    split
    · rename_i h
      change m (offset k.block ((a-k.block).toNat+s.taken)) = _
      rw [Nat.add_comm]
    · rfl
  have early : ((compact s).1 ≠ 0 || s.taken == 0) = false := by simp [run, take']
  unfold expected
  dsimp only
  change (if (compact s).1 ≠ 0 || s.taken == 0 then (_ : Word × Bytes) else _).2 = _
  simp only [early, Bool.false_eq_true, if_false]
  rw [payload, base]
  unfold formatAfter slotsAfter headerView
  exact (by simpa only [Nat.zero_add] using rangedSlotsFold k.space _ 0 _)

private theorem basePayloadComm {os : OS} {k : Public} (geom : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (base : Word) (taken len : Nat) (room : taken+len ≤ capacity) :
    payloadView (headerView m k.space base) k.block taken len =
      headerView (payloadView m k.block taken len) k.space base := by
  funext a
  by_cases into : (a-k.block).toNat < len
  · have point (i : Nat) (hi : i < capacity) : ¬ (spaceLoan k).Contains (offset k.block i) := by
      intro loc
      exact geom.separation _ loc
        (fitContains (offsetFits (blockLoan k) geom.blockValid i 1 (by show _ ≤ capacity; omega) (by decide) .read))
    have src := point (taken+(a-k.block).toNat) (by omega)
    have dest : ¬ (spaceLoan k).Contains a := by
      have atOff : a = offset k.block (a-k.block).toNat := by
        unfold offset
        rw [BitVec.ofNat_toNat]
        bv_omega
      exact atOff ▸ point (a-k.block).toNat (by omega)
    rw [headerOutside geom.spaceValid dest]
    unfold payloadView
    simp only [if_pos into]
    exact headerOutside geom.spaceValid src _ _
  · have congr (x y : Bytes) (p v : Word) (h : x a = y a) :
        encodeWord x p v a = encodeWord y p v a := by
      unfold encodeWord
      dsimp only
      split <;> simp [h]
    have changeAt (x : Bytes) : payloadView x k.block taken len a = x a := if_neg into
    rw [changeAt]
    unfold headerView
    apply congr _ _ _ _
    apply congr _ _ _ _
    exact (changeAt m).symm

theorem rangeInputView (m : Bytes) (space : Word) (n : Nat) :
    rangeSeries m (slotAt space 0) n = (List.range n).map (rangeAt m space) := by
  rw [rangeSeriesMap]
  apply List.map_congr_left
  intro i _
  simp only [rangeAt, slotAt, rangeView, offsetAdd, Nat.mul_zero, Nat.add_zero]

theorem rangeInputCons (m : Bytes) (space : Word) (n : Nat) :
    rangeSeries m (slotAt space 0) (n+1) =
      rangeAt m space 0 :: (List.range n).map (fun j => rangeAt m space (j+1)) := by
  rw [rangeInputView, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem outputSlots (raw : Quic.Reference.CrxCompact.State) (m : Bytes) (space : Word) (n : Nat) (bound : n < 4)
    (decoded : raw.ranges = rangeSeries m (slotAt space 0) (n+1))
    (success : status raw = 0) (pos : raw.taken ≠ 0) :
    let gone := decide (raw.taken = (rangeAt m space 0).stop)
    let new := fun j => shifted raw.taken (rangeAt m space j)
    (compact raw).2.ranges.length = (if gone then n else n+1) ∧
      slotsAfter raw = finalSlots new n gone := by
  dsimp only
  have rows := decoded.trans (rangeInputCons m space n)
  unfold slotsAfter
  dsimp only
  rw [compactRanges rows success pos, rows]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  by_cases gone : raw.taken = (rangeAt m space 0).stop <;>
    rcases cases with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [gone, finalSlots, List.range_succ_eq_map]

theorem checkedResultExpected {os : OS} {l : Load os.profile} {s t : State}
    (entry : Entered (machine os) l s) (small : inputCount s ≤ 4)
    (result : CheckedResult os (l := l) s t) :
    (t.cpu.regs.rax, t.cpu.mem.read) = expected s.cpu.mem.read (key l s).space (key l s).block := by
  let k := key l s
  let m := s.cpu.mem.read
  let raw := inputState s
  let take := inputTaken s
  let origin := inputOrigin s
  have g : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  apply Prod.ext
  · exact result.status.trans (expectedStatus m k.space k.block).symm
  change t.cpu.mem.read = (expected m k.space k.block).2
  by_cases go : validationSite raw = 175
  · have writing := compactSite s go
    obtain ⟨countPos, pos, room, len⟩ := compactParams small writing
    let n := inputCount s - 1
    let mid := compactIntermediate k m origin take (copyLen s)
    have nCount : inputCount s = n+1 := by unfold n; omega
    have nBound : n < 4 := by omega
    have lenCap : copyLen s ≤ capacity := by omega
    have ranges := decodeRanges m k.space k.block (inputCount s) rfl small
    change raw.ranges = _ at ranges
    rw [nCount] at ranges
    have rShape := ranges.trans (rangeInputCons m k.space n)
    have takenNat : raw.taken = take.toNat := rfl
    have baseNat : raw.base = origin.toNat := rfl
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
      simpa only [offsetZero] using middleSlot (os := os) g m origin take (copyLen s) lenCap i 0 hi (.inl rfl)
    have origHi (i : Nat) (hi : i < 4) : word mid (offset (slotAt k.space i) 8) = word m (offset (slotAt k.space i) 8) :=
      middleSlot (os := os) g m origin take (copyLen s) lenCap i 8 hi (.inr rfl)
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
      rw [middleCount (os := os) g _ _ _ _ lenCap, ← nCount]
      change word m (offset k.space countOffset) = BitVec.ofNat 64 (word m (offset k.space countOffset)).toNat
      rw [BitVec.ofNat_toNat]
      rfl
    have metadata := rewriteMetadata g.spaceValid mid take n nBound countWord
    dsimp only at metadata
    change t.cpu.mem.read = (expected m k.space k.block).2
    rw [result.compacted go, metadata.2, rawVals]
    have takenBound : take.toNat ≤ (word m (offset (slotAt k.space 0) 8)).toNat := (balance 0).2 ▸ first.2
    have retire : (word mid (offset (slotAt k.space 0) 8) - take = 0#64) ↔
        raw.taken = (rangeAt m k.space 0).stop := by
      rw [origHi 0 (by decide), takenNat, (balance 0).2, ← BitVec.toNat_inj,
        BitVec.toNat_sub_of_le takenBound]
      simp only [BitVec.toNat_zero]
      omega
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
    rw [basePayloadComm (os := os) g _ _ _ _ room, baseNat, takenNat, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.ofNat_toNat]
    rfl
  · rw [result.unchanged go]
    by_cases good : status raw = 0
    · have noTake : raw.taken = 0 := by
        by_cases zero : raw.taken = 0
        · exact zero
        · exact False.elim (go (by simp [validationSite, good, zero]))
      change m = (expected m k.space k.block).2
      unfold expected
      change m = (let out := compact raw
        if out.1 ≠ 0 || raw.taken == 0 then (BitVec.ofNat 64 out.1, m) else _).2
      simp [compact, good, noTake]
    · change m = (expected m k.space k.block).2
      unfold expected
      change m = (let out := compact raw
        if out.1 ≠ 0 || raw.taken == 0 then (BitVec.ofNat 64 out.1, m) else _).2
      simp [compact, good]

end Quic.CrxCompact.X86_64
