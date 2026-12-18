import Proofs.QuicDerTimeIteration

namespace Quic.DerTime.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m q t : Bytes} {bs : List UInt8} {k : Nat}

def Copied (p : Profile) (b : Buffers) (bs : List UInt8) (k : Nat) (m : Bytes) :=
  ∀ j < k, ∀ hj : j < bs.length, m ((b.stage p).toNat+8+j) = bs[j]

theorem Copied.nil (p : Profile) (b : Buffers) (bs : List UInt8) (m : Bytes) : Copied p b bs 0 m :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Copied.extend (h : Copied p b bs k m) {w : Nat}
    (diff : ChangedWithin ((b.stage p).toNat+8+k) ((b.stage p).toNat+8+k+w) m q)
    (eq : ∀ j < w, ∀ hj : k+j < bs.length, q ((b.stage p).toNat+8+k+j) = bs[k+j]) :
    Copied p b bs (k+w) q := by
  intro j hj small
  by_cases lt : j < k
  · rw [← h j lt small]
    apply Classical.byContradiction
    intro bad
    have := diff _ bad
    omega
  · have a := eq (j-k) (by omega) (by omega)
    simpa only [Nat.add_assoc _ k,show k+(j-k) = j by omega] using a

theorem Work.stage {k w : Nat} (fit : k+w ≤ 4)
    (diff : ChangedWithin ((b.stage p).toNat+8+k) ((b.stage p).toNat+8+k+w) m q) :
    Work p b m q := by
  intro j h
  have := diff _ h
  unfold workStart
  omega

theorem Copied.before (h : Copied p b bs k m)
    (safe : ∀ j, q j ≠ m j → j < (b.stage p).toNat+8) :
    Copied p b bs k q := by
  intro j lt small
  rw [←h j lt small]
  apply Classical.byContradiction
  intro bad
  have := safe _ bad
  omega

theorem Copied.count (h : Copied p b bs k m) (v : Address) :
    Copied p b bs k (written m (b.stage p) v) := by
  apply h.before
  intro j bad
  exact (ChangedWithin.store m v.toNat (Nat.le_refl (b.stage p).toNat)
    (Nat.le_refl ((b.stage p).toNat+8)) j bad).2

theorem slice_of_bytes (read : Address → BitVec 8) (start : Address) (xs : List UInt8)
    (agree : ∀ i (hi : i < xs.length), UInt8.ofBitVec (read (start + BitVec.ofNat 64 i)) = xs[i]) :
    DerDigits.slice read start xs.length = xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have first := agree 0 (by simp)
    simp only [List.getElem_cons_zero] at first
    change UInt8.ofBitVec (read (start + 0#64)) = x at first
    rw [BitVec.add_zero] at first
    rw [List.length_cons,DerDigits.slice]
    refine congr (congrArg List.cons ?_) (ih _ ?_)
    · rw [←first]
      simp
    · intro j hj
      have a := agree (j+1) (by simp [hj])
      rw [List.getElem_cons_succ] at a
      rw [show start + BitVec.ofNat 64 (j+1) = start + 1 + BitVec.ofNat 64 j by
        rw [Nat.add_comm,BitVec.ofNat_add,←BitVec.add_assoc]; rfl] at a
      exact a

theorem Copied.slice (h : Copied p b bs bs.length m) (g : Geometry p b) (len : bs.length ≤ 4)
    (read : Address → BitVec 8) (eq : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v)) :
    DerDigits.slice read (b.stage p + 8) bs.length = bs := by
  apply slice_of_bytes
  intro i hi
  rw [←eq,BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 by rfl,
    ←BitVec.ofNat_add,g.stageOffset (by omega),←Nat.add_assoc]
  exact h i hi hi

theorem Geometry.countCell (g : Geometry p b) : Cell p b (b.stage p) := by
  have h := g.countInside
  refine ⟨h,?_,subvalid g.stack h,g.facts.alignment⟩
  obtain ⟨_,_,a,c,d,e,_⟩ := g.facts
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + writable p
  omega

theorem Geometry.copyArea (g : Geometry p b) {k w : Nat} (fit : k+w ≤ 4) :
    inside (b.scratch p) (b.stage p + BitVec.ofNat 64 (8+k)) w := by
  obtain ⟨_,_,a,c,d,e,_⟩ := g.facts
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + writable p
  rw [g.stageOffset (by omega)]
  omega

end Quic.DerTime.Registered
