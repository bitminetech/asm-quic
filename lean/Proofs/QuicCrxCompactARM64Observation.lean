import Proofs.QuicCrxCompactARM64Public

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def slotsAfter (input : Quic.Reference.CrxCompact.State) : List Range :=
  (compact input).2.ranges ++
    if (compact input).2.ranges.length < input.ranges.length
    then [(input.ranges.getLast?.map (shifted input.taken)).getD ⟨0,0⟩] else []

def formatAfter (k : Public) (base : Nat) (count : Nat) (slots : List Range) (m : Bytes) : Bytes :=
  rangedSlots k.space (encodeWord (headerView m k.space (BitVec.ofNat 64 base))
    (offset k.space countOffset) (BitVec.ofNat 64 count)) 0 slots

theorem wordCongrAt {m m' : Bytes} {a : Word} (same : ∀ j < 8, m (offset a j) = m' (offset a j)) :
    word m a = word m' a := by
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, same 0 (by decide), same 1 (by decide),
    same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide),
    same 6 (by decide), same 7 (by decide)]

theorem sameAtWord {m m' : Bytes} {a : Word} (same : word m a = word m' a) {j : Nat} (hi : j < 8) :
    m (offset a j) = m' (offset a j) := by
  rw [← wordExtract m a j hi, ← wordExtract m' a j hi, same]

theorem wordEncode (before : Memory) (m : Bytes) (p v : Word) : word (encodeWord m p v) p = v := by
  have h : word (encodeWord m p v) p = word (encodeWord before.read8 p v) p :=
    wordCongrAt fun j hj => (encodeWordAt m p v hj).trans (encodeWordAt before.read8 p v hj).symm
  rw [h, ← write64ByteView, read64Layout, read64Written]

theorem expectedView {m : Bytes} {k : Public} (good : CanCommit m k) :
    let s := decode m k.space k.block
    (expected m k.space k.block).2 =
      formatAfter k (s.base+s.taken) (compact s).2.ranges.length (slotsAfter s)
        (payloadView m k.block s.taken (endOf s.ranges-s.taken)) := by
  dsimp only
  have build := compactedPayload m k.space k.block good.code good.taken
  dsimp only at build
  have run : (compact (decode m k.space k.block)).1 = 0 := by
    simp [compact, good.code, good.taken]
  rw [expected]
  dsimp only
  rw [run, if_neg (by simp [good.taken]), build.1, build.2]
  have fold (state : Bytes) (slots : List Range) :
      (List.range slots.length).foldl (fun state i => encodeRange state k.space i (slots[i]?.getD ⟨0,0⟩))
        state = rangedSlots k.space state 0 slots := by
    simpa only [Nat.zero_add] using rangedSlotsFold k.space state 0 slots
  rw [fold]
  rfl

theorem expectedRollback {m : Bytes} {k : Public} (skipped : ¬ CanCommit m k) :
    (expected m k.space k.block).2 = m := by
  unfold expected
  dsimp only
  by_cases statusEq : status (decode m k.space k.block) = 0
  · have zero : (decode m k.space k.block).taken = 0 :=
      Classical.byContradiction fun z => skipped ⟨statusEq,z⟩
    simp [compact, zero]
  · simp [compact, statusEq]

theorem slotsAfterFacts {s : State} (count : inputCount s ≤ 4)
    (code : status (inputState s) = 0) (positive : 0 < (inputState s).taken) :
    (slotsAfter (inputState s)).length = inputCount s ∧
      (compact (inputState s)).2.ranges.length ≤ inputCount s := by
  have view := decodedHeader s.cpu.mem (reg s.cpu 0#5) (reg s.cpu 1#5) count
  have eq : (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) := view.2.2
  obtain ⟨a, tail, shape, _⟩ := nonzeroStateValid code positive
  cases hn : inputCount s with
  | zero =>
    rw [hn, shape] at eq
    contradiction
  | succ n =>
    have out := rangeOutputSlots (inputRanges s) n (by omega) (by simpa only [hn] using eq)
      code positive
    dsimp only at out
    have final : (finalSlots (fun j => shifted (inputState s).taken (toRange (inputRanges s j))) n
        (decide ((inputState s).taken = (inputRanges s 0).2.toNat))).length = n+1 := by
      simp only [finalSlots, List.length_map, List.length_range]
    unfold slotsAfter
    rw [out.2, final, out.1]
    exact ⟨rfl, by split <;> omega⟩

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
        change addr ≠ offset (offset space (rangesOffset+16*i+8)) x
        rw [← offsetAdd space (rangesOffset+16*i) 8, offsetAdd]
        exact apart i (8+x) (by omega) (by simp) (by omega)
    · intro j x low high hx
      exact apart j x (by omega) (by simp only [List.length_cons]; omega) hx

theorem formatCount (before : Memory) {k : Public} (valid : (spaceLoan k).Valid)
    (base count : Nat) (rows : List Range) (bound : rows.length ≤ 4) (m : Bytes) :
    word (formatAfter k base count rows m) (offset k.space countOffset) = BitVec.ofNat 64 count := by
  unfold formatAfter
  apply Eq.trans _ (wordEncode before (headerView m k.space (BitVec.ofNat 64 base))
    (offset k.space countOffset) (BitVec.ofNat 64 count))
  apply wordCongrAt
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

theorem frameExpected {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) (addr : Word)
    (head : ¬ (header (key l s)).Contains addr)
    (rows : ¬ (active s.cpu.mem.read8 (key l s)).Contains addr)
    (bytes : ¬ (destination s.cpu.mem.read8 (key l s)).Contains addr) :
    (result (machine os) l s).2 addr = s.cpu.mem.read8 addr := by
  let k := key l s
  let m := s.cpu.mem.read8
  have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  change (expected m k.space k.block).2 addr = m addr
  by_cases good : CanCommit m k
  · have success : status (inputState s) = 0 := good.code
    have positive : 0 < (inputState s).taken := Nat.zero_lt_of_ne_zero good.taken
    have size := (slotsAfterFacts count success positive).1
    have room := nonzeroStateValid success positive
    obtain ⟨r, rs, hrs, r0, re, he, capacityRoom, limit⟩ := room
    have movedExact : moved m k = endOf (decode m k.space k.block).ranges -
        (decode m k.space k.block).taken := by
      unfold moved
      dsimp only
      rw [if_pos ⟨good.code, good.taken⟩]
    have valid := (sourceValid geom capacityRoom positive he movedExact).2
    have payloadUnchanged : payloadView m k.block (decode m k.space k.block).taken
        (endOf (decode m k.space k.block).ranges - (decode m k.space k.block).taken) addr = m addr := by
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
    rw [expectedView good]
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
      change j < 0+(slotsAfter (inputState s)).length at hi
      rw [size] at hi
      have fits := activeFit geom j x 1 (by rw [activeCountInput count]; omega)
        (by omega) (by decide) .write
      exact rows (eq ▸ fitContains fits)
  · rw [expectedRollback (k := k) good]

theorem expectedPublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (entry : Entered (machine os) l s) (agree : agreement (machine os) l l' s s')
    (count : inputCount s ≤ 4) :
    PublicMetadata (result (machine os) l s).2 (result (machine os) l' s').2 (key l s).space := by
  let k := key l s
  have keyEq : key l s = key l' s' := agree.1
  have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  have decoded := publicDecode (publicInput agree) count
  have input : decode s.cpu.mem.read8 k.space k.block = inputState s := rfl
  have input' : decode s'.cpu.mem.read8 k.space k.block = inputState s' := by
    change decode s'.cpu.mem.read8 (key l s).space (key l s).block = _
    rw [keyEq]
    rfl
  have statusEq := publicStatus decoded
  have pub : PublicMetadata s.cpu.mem.read8 s'.cpu.mem.read8 k.space := agree.2
  change PublicMetadata (expected s.cpu.mem.read8 k.space k.block).2
    (expected s'.cpu.mem.read8 (key l' s').space (key l' s').block).2 k.space
  rw [← keyEq]
  by_cases good : CanCommit s.cpu.mem.read8 k
  · have code : status (inputState s) = 0 := good.code
    have taken : (inputState s).taken ≠ 0 := good.taken
    have good' : CanCommit s'.cpu.mem.read8 k := by
      constructor
      · rw [input', ← statusEq]; exact code
      · rw [input', ← decoded.2.1]; exact taken
    have facts := slotsAfterFacts count code (Nat.zero_lt_of_ne_zero taken)
    have plan := planAgreement decoded
    let x := inputState s
    let x' := inputState s'
    let base := x.base+x.taken
    let num := (compact x).2.ranges.length
    let rows := slotsAfter x
    let a := payloadView s.cpu.mem.read8 k.block x.taken (endOf x.ranges-x.taken)
    let b := payloadView s'.cpu.mem.read8 k.block x.taken (endOf x.ranges-x.taken)
    have wA := expectedView good
    have wB := expectedView good'
    dsimp only at wA wB
    rw [input] at wA
    rw [input', ← plan.1, ← plan.2, ← decoded.1, ← decoded.2.1, ← decoded.2.2] at wB
    rw [wA, wB]
    change PublicMetadata (formatAfter k base num rows a) (formatAfter k base num rows b) k.space
    have countA := formatCount s.cpu.mem geom.spaceValid base num rows (by change (slotsAfter (inputState s)).length ≤ 4; rw [facts.1]; exact count) a
    have countB := formatCount s'.cpu.mem geom.spaceValid base num rows (by change (slotsAfter (inputState s)).length ≤ 4; rw [facts.1]; exact count) b
    have bytesAgree {addr : Word} (loc : (spaceLoan k).Contains addr)
        (same : s.cpu.mem.read8 addr = s'.cpu.mem.read8 addr) :
        formatAfter k base num rows a addr = formatAfter k base num rows b addr := by
      have room := (nonzeroStateValid code (Nat.zero_lt_of_ne_zero taken))
      obtain ⟨_, _, _, _, _, _, cap, _⟩ := room
      apply formatPoint
      change payloadView s.cpu.mem.read8 k.block x.taken (endOf x.ranges-x.taken) addr =
        payloadView s'.cpu.mem.read8 k.block x.taken (endOf x.ranges-x.taken) addr
      rw [payloadSpaceOutside geom _ _ _ (by dsimp [x]; omega) loc,
        payloadSpaceOutside geom _ _ _ (by dsimp [x]; omega) loc]
      exact same
    have sharedWord (offsetIn : Nat) (width : offsetIn+8 ≤ spaceSize)
        (same : word s.cpu.mem.read8 (offset k.space offsetIn) =
          word s'.cpu.mem.read8 (offset k.space offsetIn)) :
        word (formatAfter k base num rows a) (offset k.space offsetIn) =
          word (formatAfter k base num rows b) (offset k.space offsetIn) := by
      apply wordCongrAt
      intro j hj
      exact bytesAgree (by rw [offsetAdd]; exact spaceContainsOffset geom.spaceValid (by omega))
        (sameAtWord same hj)
    refine ⟨sharedWord baseOffset (by decide) pub.1, sharedWord takenOffset (by decide) pub.2.1,
      countA.trans countB.symm, ?_⟩
    intro j jBound jActive
    rw [countA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at jActive
    · have active : j < (word s.cpu.mem.read8 (offset k.space countOffset)).toNat := by
        rw [read64Layout]
        change j < inputCount s
        have cap := facts.2
        change num ≤ inputCount s at cap
        omega
      have eq := pub.2.2.2 j jBound active
      have hiWord := congrArg Range.stop eq
      have loWord := congrArg Range.start eq
      unfold rangeAt at *
      rw [Range.mk.injEq]
      all_goals exact ⟨congrArg BitVec.toNat (sharedWord (rangesOffset+16*j)
        (by simp only [rangesOffset, spaceSize]; omega) (BitVec.eq_of_toNat_eq loWord)),
        congrArg BitVec.toNat (sharedWord (rangesOffset+16*j+8)
        (by simp only [rangesOffset, spaceSize]; omega) (BitVec.eq_of_toNat_eq hiWord))⟩
    · change num < _
      have cap := facts.2
      change num ≤ inputCount s at cap
      omega
  · have bad' : ¬CanCommit s'.cpu.mem.read8 k := by
      intro h
      apply good
      constructor
      · rw [input, statusEq, ← input']; exact h.code
      · rw [input, decoded.2.1, ← input']; exact h.taken
    rw [expectedRollback (k := k) good, expectedRollback (k := k) bad']
    exact pub

end Quic.CrxCompact.ARM64
