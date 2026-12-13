import Expected.QuicCrxCompactBaseline

namespace Quic.CrxCompact

open Quic.Baseline
open Quic.Put24.Contract (Fits Event)

@[simp] theorem offsetZero (p : Word) : offset p 0 = p := by simp [offset]

theorem offsetAdd (p : Word) (i j : Nat) :
    offset (offset p i) j = offset p (i + j) := by
  simp [offset, BitVec.ofNat_add, BitVec.add_assoc]

theorem offsetNat (p : Word) (i : Nat) (h : p.toNat + i < 2 ^ 64) :
    (offset p i).toNat = p.toNat + i := by
  unfold offset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

theorem offsetFits (r : Region) (v : r.Valid) (i w : Nat) (h : i + w ≤ r.size)
    (pos : 0 < w) (access : Quic.Put24.Contract.Access) :
    FitsLive r ⟨access, offset r.base i, w⟩ := by
  unfold Region.Valid at v
  refine ⟨pos, ?_⟩
  unfold Fits
  simp only [offsetNat r.base i (by omega)]
  omega

theorem fitContains {r : Region} {e : Event} (h : FitsLive r e) : r.Contains e.address := by
  have ⟨pos, lower, upper⟩ := h
  exact ⟨lower, by omega⟩

theorem linkedLoad {p : Quic.Put24.Contract.Profile} :
    Quic.Put24.Contract.LoadPreserved p := by
  intro l
  rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
  bv_omega

theorem headerValid {p i k} (h : Geometry p i k) : (header k).Valid := by
  have large : (spaceLoan k).Valid := h.spaceValid
  unfold Region.Valid at *
  change k.space.toNat + spaceSize ≤ 2 ^ 64 at large
  change (offset k.space baseOffset).toNat + 24 ≤ 2 ^ 64
  rw [offsetNat k.space baseOffset (by unfold baseOffset spaceSize at *; omega)]
  unfold baseOffset spaceSize at *
  omega

theorem headerCountFits {p i k} (h : Geometry p i k) :
    FitsLive (header k) ⟨.read, offset k.space countOffset, 8⟩ := by
  have fit := offsetFits (header k) (headerValid h) 16 8 (by change 24 ≤ 24; decide) (by decide) .read
  change FitsLive (header k) ⟨.read, offset (offset k.space baseOffset) 16, 8⟩ at fit
  rw [offsetAdd] at fit
  exact fit

end Quic.CrxCompact
