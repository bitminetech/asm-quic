import Expected.QuicConnFindODCIDContract
import Init.Data.BitVec.Bitblast

namespace Quic.ConnFindODCID.Registered

open EthLib.Base.ByteOrder

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem ofLEList (v : Bytes n) :
    ofLE v = v.toList.foldr (fun b x => b.toNat + 256 * x) 0 := by
  rw [ofLE, ← Array.foldr_toList]
  rfl

private theorem foldWordBound (l : List UInt8) :
    l.foldr (fun b x => b.toNat + 256 * x) 0 < 256 ^ l.length := by
  induction l with
  | nil => decide
  | cons b rest ih =>
    have h := b.toBitVec.isLt
    change b.toNat < 256 at h
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    omega

theorem ofLEBound (v : Bytes n) : ofLE v < 256 ^ n := by
  simpa [ofLEList] using foldWordBound v.toList

theorem sizeWord (r : Read memory) (m : memory) (a : Word) :
    (r.word m a).toNat = r.number m a 8 := by
  have h : r.number m a 8 < 2 ^ 64 := ofLEBound (r.bytes m a 8)
  simp [Read.word, Nat.mod_eq_of_lt h]

private theorem foldWordInjective (a b : List UInt8) (same : a.length = b.length)
    (values : a.foldr (fun d x => d.toNat + 256 * x) 0 =
      b.foldr (fun d x => d.toNat + 256 * x) 0) : a = b := by
  induction a generalizing b with
  | nil => simpa using same.symm
  | cons byte tail ih =>
    cases b with
    | nil => simp at same
    | cons other rest =>
      simp only [List.foldr_cons] at values
      have hb := byte.toBitVec.isLt
      have ho := other.toBitVec.isLt
      change byte.toNat < 256 at hb
      change other.toNat < 256 at ho
      have digits : byte.toNat = other.toNat := by omega
      have byteEq : byte = other := UInt8.toNat_inj.mp digits
      have tails : tail.foldr (fun d x => d.toNat + 256 * x) 0 =
          rest.foldr (fun d x => d.toNat + 256 * x) 0 := by omega
      simp only [List.length_cons, Nat.succ.injEq] at same
      rw [byteEq, ih rest same tails]

theorem wordBytes {a b : Bytes 8} :
    (BitVec.ofNat 64 (ofLE a) = BitVec.ofNat 64 (ofLE b)) ↔ a = b := by
  constructor
  · intro h
    have ha : ofLE a < 2 ^ 64 := ofLEBound a
    have hb : ofLE b < 2 ^ 64 := ofLEBound b
    have he := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
    rw [ofLEList, ofLEList] at he
    exact Vector.toList_inj.mp (foldWordInjective a.toList b.toList (by simp) he)
  · intro h
    rw [h]

theorem chunkRead (r : Read memory) (m : memory) (a : Word) (i : Nat)
    (h : i * 8 + 8 ≤ n) :
    chunk (r.bytes m a n) i h = r.bytes m (a + BitVec.ofNat 64 (i * 8)) 8 := by
  apply Vector.ext
  intro j hj
  simp [chunk, Read.bytes, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem chunkAll {a b : Bytes (n * 8)}
    (h : ∀ i : Fin n, chunk a i.val (by omega) = chunk b i.val (by omega)) : a = b := by
  apply Vector.ext
  intro j hj
  have hi : j / 8 < n := by omega
  have hit := congrArg (fun v : Bytes 8 => v[j % 8]'(by omega)) (h ⟨j/8,hi⟩)
  simp only [chunk, Vector.getElem_ofFn] at hit
  have hj' : j / 8 * 8 + j % 8 = j := by omega
  simpa only [hj'] using hit

private theorem eqOfNne {a b : α} (h : ¬ a ≠ b) : a = b := Classical.byContradiction h

theorem hit_iff (q : Query) (s : Slot) : check q s = .hit ↔ slotMatches q s = true := by
  constructor
  · intro hit
    unfold check at hit
    by_cases used : s.used = 0
    · rw [if_pos used] at hit
      contradiction
    rw [if_neg used] at hit
    by_cases role : s.role = 0
    · rw [if_pos role] at hit
      contradiction
    rw [if_neg role] at hit
    by_cases state : s.state ≠ 1
    · rw [if_pos state] at hit
      contradiction
    rw [if_neg state] at hit
    by_cases socket : s.socket ≠ q.socket
    · rw [if_pos socket] at hit
      contradiction
    rw [if_neg socket] at hit
    by_cases length : s.originalId.length ≠ q.id.length
    · rw [if_pos length] at hit
      contradiction
    rw [if_neg length] at hit
    by_cases id0 : chunk s.originalId.body 0 (by decide) ≠ chunk q.id.body 0 (by decide)
    · rw [if_pos id0] at hit
      contradiction
    rw [if_neg id0] at hit
    by_cases id1 : chunk s.originalId.body 1 (by decide) ≠ chunk q.id.body 1 (by decide)
    · rw [if_pos id1] at hit
      contradiction
    rw [if_neg id1] at hit
    by_cases id2 : chunk s.originalId.body 2 (by decide) ≠ chunk q.id.body 2 (by decide)
    · rw [if_pos id2] at hit
      contradiction
    rw [if_neg id2] at hit
    by_cases address0 : chunk s.address 0 (by decide) ≠ chunk q.address 0 (by decide)
    · rw [if_pos address0] at hit
      contradiction
    rw [if_neg address0] at hit
    by_cases address1 : chunk s.address 1 (by decide) ≠ chunk q.address 1 (by decide)
    · rw [if_pos address1] at hit
      contradiction
    rw [if_neg address1] at hit
    by_cases address2 : chunk s.address 2 (by decide) ≠ chunk q.address 2 (by decide)
    · rw [if_pos address2] at hit
      contradiction
    rw [if_neg address2] at hit
    by_cases address3 : chunk s.address 3 (by decide) ≠ chunk q.address 3 (by decide)
    · rw [if_pos address3] at hit
      contradiction
    rw [if_neg address3] at hit
    have body : s.originalId.body = q.id.body := by
      apply chunkAll (n := 3)
      intro i
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi with e | e | e
      · simpa only [e] using (eqOfNne id0)
      · simpa only [e] using (eqOfNne id1)
      · simpa only [e] using (eqOfNne id2)
    have addr : s.address = q.address := by
      apply chunkAll (n := 4)
      intro i
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hi with e | e | e | e
      · simpa only [e] using (eqOfNne address0)
      · simpa only [e] using (eqOfNne address1)
      · simpa only [e] using (eqOfNne address2)
      · simpa only [e] using (eqOfNne address3)
    have id : s.originalId = q.id := by
      calc
        s.originalId = ⟨s.originalId.length,s.originalId.body⟩ := by cases s.originalId; rfl
        _ = ⟨q.id.length,q.id.body⟩ := by rw [eqOfNne length, body]
        _ = q.id := by cases q.id; rfl
    simp only [slotMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨used,role⟩,eqOfNne state⟩,eqOfNne socket⟩,id⟩,addr⟩
  · intro matchesSlot
    simp only [slotMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at matchesSlot
    rcases matchesSlot with ⟨⟨⟨⟨⟨used,role⟩,state⟩,socket⟩,id⟩,addr⟩
    unfold check
    rw [if_neg used, if_neg role]
    simp [state, socket, id, addr]

theorem checksLength (q : Query) (slots : List Slot) : (checks q slots).length ≤ slots.length := by
  induction slots with
  | nil => simp [checks]
  | cons s tail ih =>
    by_cases h : check q s = .hit <;> simp [checks, h] <;> omega

def firstFrom (q : Query) (slots : List Slot) (start : Nat) : Option Nat :=
  ((slots.zipIdx start).find? fun (slot, _) => slotMatches q slot).map Prod.snd

def hitAt (start : Nat) : List Check → Option Nat
  | [] => none
  | c :: cs => if c = .hit then some start else hitAt (start+1) cs

theorem hitAtChecks (q : Query) (slots : List Slot) (start : Nat) :
    hitAt start (checks q slots) = firstFrom q slots start := by
  induction slots generalizing start with
  | nil => rfl
  | cons s tail ih =>
    by_cases h : check q s = .hit
    · have hs := (hit_iff q s).mp h
      simp [checks, h, hitAt, firstFrom, List.zipIdx_cons, hs]
    · have hs : slotMatches q s = false := by
        cases e : slotMatches q s
        · rfl
        · exact False.elim (h ((hit_iff q s).mpr e))
      simpa [checks, h, hitAt, firstFrom, List.zipIdx_cons, hs] using ih (start+1)

def publicResult : Path → Word × Option Word
  | .tooSmall => (1, none)
  | .malformed => (0, some 0)
  | .lookup visits =>
    (0, some (BitVec.ofNat 64
      (((hitAt 0 visits).map (ConnAt.slotOffset ConnAt.tableOffset)).getD 0)))

theorem answer_path (r : Read memory) (m : memory) (b : Buffers)
    (htable : r.table m b = ConnAt.tableOffset) :
    r.answer m b = publicResult (r.path m b) := by
  unfold Read.answer Read.path
  by_cases short : r.capacity m b < 32
  · simp [ConnFindODCID.result, short, publicResult]
  by_cases malformed : 20 < (r.cid m b.cid).size
  · simp [ConnFindODCID.result, Read.query, short, malformed, publicResult]
  have hlen : ¬ 20 < (r.query m b).id.size := malformed
  simp [ConnFindODCID.result, short, malformed, hlen, publicResult, hitAtChecks, firstFrom,
    ConnFindODCID.first, htable]

end Quic.ConnFindODCID.Registered
