import Proofs.QuicCrxCompactPositive
import Proofs.QuicCrxCompactRISCV64Public

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


open Quic.Reference.CrxCompact Quic.CrxCompact.MemoryAlgebra Quic.CrxCompact.Format

def CanCommit (m : Bytes) (k : Public) : Prop :=
  status (Quic.CrxCompact.decode m k.space k.block) = 0 ∧
    (Quic.CrxCompact.decode m k.space k.block).taken ≠ 0

theorem expectedRollback {m : Bytes} {k : Public} (skipped : ¬ CanCommit m k) :
    (expected m k.space k.block).2 = m := by
  unfold expected
  dsimp only
  by_cases statusEq : status (Quic.CrxCompact.decode m k.space k.block) = 0
  · have zero : (Quic.CrxCompact.decode m k.space k.block).taken = 0 :=
      Classical.byContradiction fun z => skipped ⟨statusEq,z⟩
    simp [compact, zero]
  · simp [compact, statusEq]

theorem slotsAfterFacts {l : Load .linuxRV} {s : Guest}
    (count : (countWord l s).toNat ≤ 4) (go : willMove l s) :
    (slotsAfter (inputState l s)).length = (countWord l s).toNat ∧
      (compact (inputState l s)).2.ranges.length ≤ (countWord l s).toNat := by
  obtain ⟨r,rs,shape,_⟩ := nonzeroStateValid go.1 (Nat.zero_lt_of_ne_zero go.2)
  have ranges := decodedList count
  have pos : 0 < (countWord l s).toNat := by
    have len := congrArg List.length ranges
    rw [shape,List.length_cons,List.length_map,List.length_range] at len
    omega
  let n := (countWord l s).toNat-1
  have eq : (countWord l s).toNat = n+1 := by unfold n; omega
  rw [eq] at ranges
  have facts := outputSlots (inputState l s) (liveByte s s.machine) (key l s).space n (by omega) ranges go.1 go.2
  dsimp only at facts
  constructor
  · rw [facts.2, finalSlots, List.length_map, List.length_range, ← eq]
  · rw [facts.1, eq]
    split <;> omega

theorem sameAtWord {m m' : Bytes} {a : Word} (same : word m a = word m' a) {j : Nat} (hi : j < 8) :
    m (offset a j) = m' (offset a j) :=
  (wordExtract m a j hi).symm.trans ((congrArg (fun w : Word => (w >>> (8*j)).truncate 8) same).trans
    (wordExtract m' a j hi))

theorem spaceContainsOffset {k : Public} (geom : (spaceLoan k).Valid) {i : Nat} (bound : i < spaceSize) :
    (spaceLoan k).Contains (offset k.space i) :=
  fitContains (offsetFits (spaceLoan k) geom i 1 (by change i+1 ≤ spaceSize; omega) (by decide) .read)

theorem activeFit {m : Bytes} {k : Public}
    (g : Geometry .linuxRV (linkedImage .linuxRV) k) (i j : Nat)
    (hi : i < activeCount m k) (hj : j < 16) :
    (active m k).Contains (offset (slotAt k.space i) j) := by
  have count : activeCount m k ≤ 4 := by
    unfold activeCount
    dsimp only
    split <;> omega
  have v : (active m k).Valid := by
    have sv : k.space.toNat + spaceSize ≤ 2^64 := g.spaceValid
    change (offset k.space rangesOffset).toNat + 16 * activeCount m k ≤ 2^64
    rw [offsetNat k.space rangesOffset (by unfold rangesOffset spaceSize at *; omega)]
    unfold rangesOffset spaceSize at *
    omega
  rw [slotAt, offsetAdd]
  have fit := fitContains (offsetFits (active m k) v (16 * i+j) 1
    (by change _ ≤ 16*activeCount m k; omega) (by decide) .read)
  simpa only [active, offsetAdd, Nat.add_assoc] using fit

theorem rangeWordOutside {k : Public} (valid : (spaceLoan k).Valid)
    {j x i : Nat} (hj : j < 4) (hx : x < 8) (hi : i < 8) :
    offset (offset k.space countOffset) x ≠ offset (slotAt k.space j) i ∧
    offset (offset k.space countOffset) x ≠ offset (offset (slotAt k.space j) 8) i := by
  rw [slotAt, offsetAdd, offsetAdd, offsetAdd, offsetAdd]
  constructor <;> apply splitSpaceOffsets valid <;> simp only [countOffset, rangesOffset, spaceSize] <;> omega

theorem rangedSlotsOutside (space : Word) (m : Bytes) (i : Nat) (rows : List Range) (addr : Word)
    (apart : ∀ j x, i ≤ j → j < i + rows.length → x < 16 → addr ≠ offset (slotAt space j) x) :
    rangedSlots space m i rows addr = m addr := by
  induction rows generalizing m i with
  | nil => rfl
  | cons r rows ih =>
    unfold rangedSlots
    rw [ih]
    · unfold encodeRange
      rw [encodeWordUnchanged, encodeWordUnchanged]
      · intro x hx
        change addr ≠ offset (slotAt space i) x
        exact apart i x (by omega) (by simp) (by omega)
      · intro x hx
        change addr ≠ offset (offset space (rangesOffset+16 * i+8)) x
        rw [← offsetAdd space (rangesOffset+16 * i) 8, offsetAdd]
        exact apart i (8+x) (by omega) (by simp) (by omega)
    · intro j x low high hx
      exact apart j x (by omega) (by simp only [List.length_cons]; omega) hx

theorem formatCount {k : Public} (valid : (spaceLoan k).Valid)
    (base count : Nat) (rows : List Range) (bound : rows.length ≤ 4) (m : Bytes) :
    word (formatAfter k base count rows m) (offset k.space countOffset) = BitVec.ofNat 64 count := by
  unfold formatAfter
  apply Eq.trans _ (wordEncode (headerView m k.space (BitVec.ofNat 64 base))
    (offset k.space countOffset) (BitVec.ofNat 64 count))
  apply wordCongr
  intro x hx
  apply rangedSlotsOutside
  intro j i lo hi within
  by_cases small : i < 8
  · exact (rangeWordOutside valid (by omega) hx small).1
  · rw [show i = 8+(i-8) by omega, ← offsetAdd]
    exact (rangeWordOutside valid (by omega) hx (by omega : i-8 < 8)).2

theorem formatPoint {k : Public} {m m' : Bytes} {addr : Word}
    (base count : Nat) (rows : List Range) (same : m addr = m' addr) :
    formatAfter k base count rows m addr = formatAfter k base count rows m' addr := by
  have write (a b : Bytes) (p v : Word) (agree : a addr = b addr) :
      encodeWord a p v addr = encodeWord b p v addr := by
    unfold encodeWord
    dsimp only
    split
    · rfl
    · exact agree
  have all (a b : Bytes) (i : Nat) (rs : List Range) (eq : a addr = b addr) :
      rangedSlots k.space a i rs addr = rangedSlots k.space b i rs addr := by
    induction rs generalizing a b i with
    | nil => exact eq
    | cons r rest ih =>
      unfold rangedSlots encodeRange
      exact ih _ _ _ (write _ _ _ _ (write _ _ _ _ eq))
  unfold formatAfter headerView
  exact all _ _ _ _ (write _ _ _ _ (write _ _ _ _ (write _ _ _ _ same)))

theorem planAgreement {a b : Quic.Reference.CrxCompact.State}
    (rel : a.base = b.base ∧ a.taken = b.taken ∧ a.ranges = b.ranges) :
    (compact a).2.ranges = (compact b).2.ranges ∧ slotsAfter a = slotsAfter b := by
  have code := publicStatus rel
  have ranges : (compact a).2.ranges = (compact b).2.ranges := by
    unfold compact
    dsimp only
    rw [code, rel.2.1, rel.2.2]
    split
    · exact rel.2.2
    · rfl
  exact ⟨ranges, by unfold slotsAfter; rw [ranges, rel.2.1, rel.2.2]⟩

theorem frameExpected {l : Load .linuxRV} {s : Guest}
    (entry : Entered machine l s) (count : (countWord l s).toNat ≤ 4) (addr : Word)
    (head : ¬ (header (key l s)).Contains addr)
    (rows : ¬ (active (liveByte s s.machine) (key l s)).Contains addr)
    (bytes : ¬ (destination (liveByte s s.machine) (key l s)).Contains addr) :
    (result machine l s).2 addr = (liveByte s s.machine) addr := by
  let k := key l s
  let m := (liveByte s s.machine)
  have geom : Geometry .linuxRV (linkedImage .linuxRV) k := entry.2.1
  change (expected m k.space k.block).2 addr = m addr
  by_cases good : CanCommit m k
  · have success : status (inputState l s) = 0 := good.1
    have positive : 0 < (inputState l s).taken := Nat.zero_lt_of_ne_zero good.2
    have size := (slotsAfterFacts count good).1
    have room := nonzeroStateValid success positive
    obtain ⟨r, rs, hrs, r0, re, he, capacityRoom, limit⟩ := room
    have movedExact : moved m k = endOf (Quic.CrxCompact.decode m k.space k.block).ranges -
        (Quic.CrxCompact.decode m k.space k.block).taken := by
      unfold moved
      dsimp only
      rw [if_pos ⟨good.1, good.2⟩]
    have valid : (destination m k).Valid := by
      have bv : k.block.toNat + capacity ≤ 2^64 := geom.blockValid
      change k.block.toNat + moved m k ≤ 2^64
      rw [movedExact]
      change endOf (inputState l s).ranges ≤ capacity at capacityRoom
      change k.block.toNat + (endOf (inputState l s).ranges - (inputState l s).taken) ≤ 2^64
      omega
    have payloadUnchanged : payloadView m k.block (Quic.CrxCompact.decode m k.space k.block).taken
        (endOf (Quic.CrxCompact.decode m k.space k.block).ranges - (Quic.CrxCompact.decode m k.space k.block).taken) addr = m addr := by
      unfold payloadView
      dsimp only
      split
      · rename_i hi
        have fits := offsetFits (destination m k) valid (addr-k.block).toNat 1
          (by change _ ≤ moved m k; rw [movedExact]; omega) (by decide) .write
        have same : offset k.block (addr-k.block).toNat = addr := by
          unfold offset
          rw [BitVec.ofNat_toNat]
          bv_omega
        have loc := fitContains fits
        change (destination m k).Contains (offset k.block (addr-k.block).toNat) at loc
        exact False.elim (bytes (same ▸ loc))
      · rfl
    have atHeader (i : Nat) (hi : i < 24) :
        (header k).Contains (offset (offset k.space baseOffset) i) :=
      fitContains (offsetFits (header k) (headerValid geom) i 1
        (by change i+1 ≤ 24; omega) (by decide) .write)
    rw [expectedView (k := k) good.1 good.2]
    unfold formatAfter headerView
    rw [rangedSlotsOutside]
    · rw [encodeWordUnchanged, encodeWordUnchanged, encodeWordUnchanged, payloadUnchanged]
      · exact fun j hj eq => head (eq ▸ atHeader j (by omega))
      · intro j hj eq
        have loc := atHeader (8+j) (by omega)
        rw [offsetAdd, ← Nat.add_assoc, ← offsetAdd] at loc
        exact head (eq ▸ loc)
      · intro j hj eq
        have loc := atHeader (16+j) (by omega)
        rw [offsetAdd, ← Nat.add_assoc, ← offsetAdd] at loc
        exact head (eq ▸ loc)
    · intro j x lo hi hx eq
      change j < 0+(slotsAfter (inputState l s)).length at hi
      rw [size] at hi
      have active : activeCount m k = (countWord l s).toNat := if_pos count
      have fits := activeFit geom j x (by rw [active]; omega) hx
      exact rows (eq ▸ fits)
  · rw [expectedRollback (k := k) good]

theorem expectedPublic {l l' : Load .linuxRV} {s s' : Guest}
    (entry : Entered machine l s) (agree : agreement machine l l' s s')
    (count : (countWord l s).toNat ≤ 4) :
    PublicMetadata (result machine l s).2 (result machine l' s').2 (key l s).space := by
  let k := key l s
  have keyEq : key l s = key l' s' := agree.1
  have geom : Geometry .linuxRV (linkedImage .linuxRV) k := entry.2.1
  have decoded := publicDecode (publicInput agree) count
  have input : Quic.CrxCompact.decode (liveByte s s.machine) k.space k.block = inputState l s := rfl
  have input' : Quic.CrxCompact.decode (liveByte s' s'.machine) k.space k.block = inputState l' s' := by
    change Quic.CrxCompact.decode (liveByte s' s'.machine) (key l s).space (key l s).block = _
    rw [keyEq]
    rfl
  have statusEq := publicStatus decoded
  have pub : PublicMetadata (liveByte s s.machine) (liveByte s' s'.machine) k.space := agree.2
  change PublicMetadata (expected (liveByte s s.machine) k.space k.block).2
    (expected (liveByte s' s'.machine) (key l' s').space (key l' s').block).2 k.space
  rw [← keyEq]
  by_cases good : CanCommit (liveByte s s.machine) k
  · have code : status (inputState l s) = 0 := good.1
    have taken : (inputState l s).taken ≠ 0 := good.2
    have good' : CanCommit (liveByte s' s'.machine) k := by
      constructor
      · rw [input', ← statusEq]; exact code
      · rw [input', ← decoded.2.1]; exact taken
    have facts := slotsAfterFacts count good
    have plan := planAgreement decoded
    let x := inputState l s
    let x' := inputState l' s'
    let base := x.base+x.taken
    let num := (compact x).2.ranges.length
    let rows := slotsAfter x
    let a := payloadView (liveByte s s.machine) k.block x.taken (endOf x.ranges-x.taken)
    let b := payloadView (liveByte s' s'.machine) k.block x.taken (endOf x.ranges-x.taken)
    have wA := expectedView (k := k) good.1 good.2
    have wB := expectedView (k := k) good'.1 good'.2
    dsimp only at wA wB
    rw [input] at wA
    rw [input', ← plan.1, ← plan.2, ← decoded.1, ← decoded.2.1, ← decoded.2.2] at wB
    rw [wA, wB]
    change PublicMetadata (formatAfter k base num rows a) (formatAfter k base num rows b) k.space
    have countA := formatCount geom.spaceValid base num rows (by change (slotsAfter (inputState l s)).length ≤ 4; rw [facts.1]; exact count) a
    have countB := formatCount geom.spaceValid base num rows (by change (slotsAfter (inputState l s)).length ≤ 4; rw [facts.1]; exact count) b
    have bytesAgree {addr : Word} (loc : (spaceLoan k).Contains addr)
        (same : (liveByte s s.machine) addr = (liveByte s' s'.machine) addr) :
        formatAfter k base num rows a addr = formatAfter k base num rows b addr := by
      have room := (nonzeroStateValid code (Nat.zero_lt_of_ne_zero taken))
      obtain ⟨_, _, _, _, _, _, cap, _⟩ := room
      apply formatPoint
      change payloadView (liveByte s s.machine) k.block x.taken (endOf x.ranges-x.taken) addr =
        payloadView (liveByte s' s'.machine) k.block x.taken (endOf x.ranges-x.taken) addr
      have outside : ¬ (blockLoan k).Contains addr := fun conflict => geom.separation _ loc conflict
      have len : endOf x.ranges - x.taken ≤ capacity := by dsimp [x]; omega
      rw [payloadOutside geom.blockValid _ _ _ _ len outside,
        payloadOutside geom.blockValid _ _ _ _ len outside]
      exact same
    have sharedWord (offsetIn : Nat) (width : offsetIn+8 ≤ spaceSize)
        (same : word (liveByte s s.machine) (offset k.space offsetIn) =
          word (liveByte s' s'.machine) (offset k.space offsetIn)) :
        word (formatAfter k base num rows a) (offset k.space offsetIn) =
          word (formatAfter k base num rows b) (offset k.space offsetIn) := by
      apply wordCongr
      intro j hj
      exact bytesAgree (by rw [offsetAdd]; exact spaceContainsOffset geom.spaceValid (by omega))
        (sameAtWord same hj)
    refine ⟨sharedWord baseOffset (by decide) pub.1, sharedWord takenOffset (by decide) pub.2.1,
      countA.trans countB.symm, ?_⟩
    intro j jBound jActive
    rw [countA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at jActive
    · have active : j < (word (liveByte s s.machine) (offset k.space countOffset)).toNat := by
        change j < (countWord l s).toNat
        have cap := facts.2
        change num ≤ (countWord l s).toNat at cap
        omega
      have eq := pub.2.2.2 j jBound active
      have hiWord := congrArg Range.stop eq
      have loWord := congrArg Range.start eq
      unfold rangeAt at *
      rw [Range.mk.injEq]
      all_goals exact ⟨congrArg BitVec.toNat (sharedWord (rangesOffset+16 * j)
        (by simp only [rangesOffset, spaceSize]; omega) (BitVec.eq_of_toNat_eq loWord)),
        congrArg BitVec.toNat (sharedWord (rangesOffset+16 * j+8)
        (by simp only [rangesOffset, spaceSize]; omega) (BitVec.eq_of_toNat_eq hiWord))⟩
    · change num < _
      have cap := facts.2
      change num ≤ (countWord l s).toNat at cap
      omega
  · have bad' : ¬CanCommit (liveByte s' s'.machine) k := by
      intro h
      apply good
      constructor
      · rw [input, statusEq, ← input']; exact h.1
      · rw [input, decoded.2.1, ← input']; exact h.2
    rw [expectedRollback (k := k) good, expectedRollback (k := k) bad']
    exact pub

end Quic.CrxCompact.RISCV64
