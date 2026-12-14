import Proofs.QuicActionGeometry

namespace Quic.Action.Registered

open Quic.Baseline

instance (r : Region) (p : Address) : Decidable (r.Contains p) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

def overwrite (before : ByteMemory) (r : Region) (bytes : Nat → BitVec 8) : ByteMemory :=
  fun a => if r.Contains a then bytes (a.toNat - r.base.toNat) else before a

def writeWord (before : ByteMemory) (address value : Address) : ByteMemory :=
  overwrite before ⟨address, 8⟩ (byte value.toNat)

def clear (before : ByteMemory) (address : Address) (n : Nat) : ByteMemory :=
  overwrite before ⟨address, n⟩ (fun _ => 0)

theorem insideOverwrite {r : Region} {before : ByteMemory} {bytes : Nat → BitVec 8} {i : Nat}
    (valid : r.Valid) (inside : i < r.size) :
    overwrite before r bytes (address r.base i) = bytes i := by
  have bound := valid
  unfold Region.Valid at bound
  rw [overwrite, if_pos (addressIn valid inside), addressNat (by omega)]
  congr 1
  omega

theorem outsideOverwrite {r : Region} {before : ByteMemory} {bytes : Nat → BitVec 8} {a : Address}
    (outside : ¬ r.Contains a) : overwrite before r bytes a = before a := if_neg outside

theorem relativeContains {r : Region} {start size i : Nat}
    (valid : r.Valid) (sub : start + size ≤ r.size) (inside : i < r.size) (positive : 0 < size) :
    (Region.mk (address r.base start) size).Contains (address r.base i) ↔
      start ≤ i ∧ i < start + size := by
  have bound := valid
  unfold Region.Valid at bound
  change (address r.base start).toNat ≤ (address r.base i).toNat ∧
    (address r.base i).toNat < (address r.base start).toNat + size ↔ _
  rw [addressNat (by omega), addressNat (by omega : r.base.toNat + i < 2^64)]
  omega

theorem subRegion {r : Region} {start size : Nat}
    (valid : r.Valid) (sub : start + size ≤ r.size) (positive : 0 < size) :
    (Region.mk (address r.base start) size).Valid ∧
    ∀ a, (Region.mk (address r.base start) size).Contains a → r.Contains a := by
  have bound := valid
  unfold Region.Valid at bound
  have startNat : (address r.base start).toNat = r.base.toNat + start := addressNat (by omega)
  refine ⟨?_, ?_⟩
  · change (address r.base start).toNat + size ≤ 2^64
    omega
  · intro a inside
    unfold Region.Contains at inside ⊢
    change (address r.base start).toNat ≤ a.toNat ∧
      a.toNat < (address r.base start).toNat + size at inside
    omega

theorem clearZero (before : ByteMemory) (a : Address) : clear before a 0 = before := by
  funext b
  apply outsideOverwrite
  unfold Region.Contains
  dsimp only
  omega

theorem clearStep (before : ByteMemory) (a : Address) (n : Nat)
    (bounds : a.toNat + (8 + n) ≤ 2^64) :
    clear (writeWord before a 0) (address a 8) n = clear before a (8 + n) := by
  by_cases zero : n = 0
  · subst n
    rw [clearZero]
    simp [clear, writeWord, show byte 0 = (fun _ => 0) by funext i; simp [byte]]
  · have nat : (address a 8).toNat = a.toNat + 8 := addressNat (by omega)
    funext b
    unfold clear writeWord overwrite Region.Contains
    dsimp only
    simp only [nat]
    split <;> rename_i right
    · rw [if_pos (by omega)]
    · split <;> rename_i whole
      · rw [if_pos (by omega)]
        simp [byte]
      · rw [if_neg (by omega)]

def withHeader (before : ByteMemory) (k : Public) (kind : Address) : ByteMemory :=
  writeWord (writeWord before (address k.actions k.actionOffset) (BitVec.ofNat 64 k.requested))
    (address k.actions (k.actionOffset + 8)) kind

def withPayload (before : ByteMemory) (k : Public) (kind : Address) : ByteMemory :=
  clear (withHeader before k kind) (address k.actions (k.actionOffset + 16)) (k.requested - 16)

def published (before : ByteMemory) (k : Public) (kind : Address) : ByteMemory :=
  writeWord (writeWord (withPayload before k kind) (address k.actions 16)
    (BitVec.ofNat 64 (k.count + k.requested))) k.output (BitVec.ofNat 64 k.actionOffset)

theorem unchangedCompleted {k : Public} {kind : Address} (short : ¬ k.fits) (before : ByteMemory) :
    Completed k kind before before := by
  have noCommit : k.commit kind = none := append_eq_none (Nat.lt_of_not_ge short)
  simp [Completed, noCommit, stateByte, outputByte]

theorem relativeContainsAny {r : Region} {start size i : Nat}
    (valid : r.Valid) (sub : start + size ≤ r.size) (inside : i < r.size) :
    (Region.mk (address r.base start) size).Contains (address r.base i) ↔
      start ≤ i ∧ i < start + size := by
  by_cases positive : 0 < size
  · exact relativeContains valid sub inside positive
  · have zero : size = 0 := by omega
    subst size
    unfold Region.Contains
    dsimp only
    omega

theorem publishedMatches {p : Quic.Put24.Contract.Profile} {k : Public} {image : List UInt8}
    (g : Geometry p image k) (fit : k.fits) (before : ByteMemory) (kind : Address) :
    Completed k kind before (published before k kind) := by
  have commit : k.commit kind = some ⟨k.count + k.requested, k.actionOffset, k.requestValue kind⟩ :=
    append_eq_some fit
  have le : k.actionOffset + k.requested ≤ k.extent := fit
  have off : 24 ≤ k.actionOffset := offsetGe k
  have min : 16 ≤ k.requested := g.admitted.2.2.1
  have total : k.extent ≤ 2^64 := by
    have h := g.listValid
    change k.actions.toNat + k.extent ≤ 2^64 at h
    omega
  have used : k.count + k.requested < 2^64 := by
    have h : k.actionOffset = 24 + k.count := rfl
    omega
  have len : k.requested < 2^64 := by omega
  have off64 : k.actionOffset < 2^64 := by omega
  have inList {a : Address} (s w : Nat) (within : s + w ≤ k.extent)
      (h : (Region.mk (address k.actions s) w).Contains a) : k.list.Contains a := by
    by_cases pos : 0 < w
    · exact (subRegion g.listValid within pos).2 a h
    · change (address k.actions s).toNat ≤ a.toNat ∧
        a.toNat < (address k.actions s).toNat + w at h
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have out : ¬ k.result.Contains (address k.actions i) :=
      g.listResult _ (addressIn g.listValid hi)
    change ¬ (Region.mk k.output 8).Contains (address k.actions i) at out
    have c := relativeContainsAny g.listValid (start := 16) (size := 8) (by
      change 16 + 8 ≤ k.extent; omega) hi
    have h0 := relativeContainsAny g.listValid (start := k.actionOffset) (size := 8) (by
      change k.actionOffset + 8 ≤ k.extent; omega) hi
    have h1 := relativeContainsAny g.listValid (start := k.actionOffset + 8) (size := 8) (by
      change k.actionOffset + 8 + 8 ≤ k.extent; omega) hi
    have hz := relativeContainsAny g.listValid (start := k.actionOffset + 16)
      (size := k.requested - 16) (by change k.actionOffset + 16 + (k.requested - 16) ≤ k.extent; omega) hi
    have ofNat (n : Nat) (bound : n < 2^64) : (BitVec.ofNat 64 n).toNat = n := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have sub (j : Nat) (within : j < k.extent) :
        (address k.actions i).toNat - (address k.actions j).toNat = i - j := by
      have b := g.listValid
      change k.actions.toNat + k.extent ≤ 2^64 at b
      rw [addressNat (by omega), addressNat (by omega : k.actions.toNat + j < 2^64)]
      omega
    change published before k kind (address k.actions i) =
      stateByte (fun j => before (address k.actions j)) (k.commit kind) i
    unfold published writeWord
    rw [outsideOverwrite out, commit]
    unfold withPayload withHeader clear writeWord overwrite stateByte
    simp only [Public.list] at c h0 h1 hz
    simp only [Public.requestValue, c, h0, h1, hz, ofNat _ used, ofNat _ len,
      sub 16 (by omega), sub k.actionOffset (by omega), sub (k.actionOffset + 8) (by omega)]
    by_cases count : 16 ≤ i ∧ i < 24
    · simp [count]
    · have notCount : ¬ (16 ≤ i ∧ i < 16 + 8) := by simpa using count
      rw [if_neg notCount, if_neg count]
      by_cases action : k.actionOffset ≤ i ∧ i < k.actionOffset + k.requested
      · rw [if_pos action]
        by_cases head : i < k.actionOffset + 8
        · have lo : k.actionOffset ≤ i ∧ i < k.actionOffset + 8 := by omega
          have noKind : ¬ (k.actionOffset + 8 ≤ i ∧ i < k.actionOffset + 8 + 8) := by omega
          have noZero : ¬ (k.actionOffset + 16 ≤ i ∧ i < k.actionOffset + 16 + (k.requested - 16)) := by omega
          have index : i - k.actionOffset < 8 := by omega
          simp [lo, noKind, noZero, actionByte, index]
        · by_cases kindField : i < k.actionOffset + 16
          · have inKind : k.actionOffset + 8 ≤ i ∧ i < k.actionOffset + 8 + 8 := by omega
            have noZero : ¬ (k.actionOffset + 16 ≤ i ∧ i < k.actionOffset + 16 + (k.requested - 16)) := by omega
            have index : ¬ i - k.actionOffset < 8 := by omega
            have mid : i - k.actionOffset < actionHeader := by unfold actionHeader; omega
            have delta : i - (k.actionOffset + 8) = i - k.actionOffset - 8 := by omega
            simp [inKind, noZero, actionByte, index, mid, delta]
          · have zeroRange : k.actionOffset + 16 ≤ i ∧
                i < k.actionOffset + 16 + (k.requested - 16) := by omega
            have index : ¬ i - k.actionOffset < 8 := by omega
            have mid : ¬ i - k.actionOffset < actionHeader := by unfold actionHeader; omega
            simp [zeroRange, actionByte, index, mid]
      · have noSize : ¬ (k.actionOffset ≤ i ∧ i < k.actionOffset + 8) := by omega
        have noKind : ¬ (k.actionOffset + 8 ≤ i ∧ i < k.actionOffset + 8 + 8) := by omega
        have noZero : ¬ (k.actionOffset + 16 ≤ i ∧ i < k.actionOffset + 16 + (k.requested - 16)) := by omega
        simp [action, noSize, noKind, noZero]
  · intro i hi
    have filled := insideOverwrite (before := writeWord (withPayload before k kind)
      (address k.actions 16) (BitVec.ofNat 64 (k.count + k.requested)))
      (bytes := byte (BitVec.ofNat 64 k.actionOffset).toNat) g.resultValid hi
    simpa [published, writeWord, commit, outputByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off64] using filled
  · intro a state out
    change ¬ (Region.mk k.output 8).Contains a at out
    have c : ¬ (Region.mk (address k.actions 16) 8).Contains a :=
      fun within => state (inList 16 8 (by omega) within)
    have h0 : ¬ (Region.mk (address k.actions k.actionOffset) 8).Contains a :=
      fun within => state (inList k.actionOffset 8 (by omega) within)
    have h1 : ¬ (Region.mk (address k.actions (k.actionOffset+8)) 8).Contains a :=
      fun within => state (inList (k.actionOffset + 8) 8 (by omega) within)
    have hz : ¬ (Region.mk (address k.actions (k.actionOffset + 16)) (k.requested - 16)).Contains a :=
      fun within => state (inList (k.actionOffset + 16) (k.requested - 16) (by omega) within)
    simp [published, withPayload, withHeader, clear, writeWord, overwrite, out, c, h0, h1, hz]

end Quic.Action.Registered
