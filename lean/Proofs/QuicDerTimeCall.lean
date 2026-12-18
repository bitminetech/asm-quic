import Proofs.QuicDerTimeBinding

namespace Quic.DerTime.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)

variable {p : Profile} {b : Buffers} {i : Nat}

def fieldKey (p : Profile) (b : Buffers) (i : Nat) (bs : List UInt8) : DerDigits.Public :=
  ⟨b.digitsEntry, b.stage p + 8, b.stage p, b.field p i, b.childSP p, b.resume p, bs⟩

theorem Geometry.stageOffset (g : Geometry p b) {off : Nat} (h : off < 64) :
    (b.stage p + BitVec.ofNat 64 off).toNat = (b.stage p).toNat + off := by
  have room := g.facts.stop
  have hi := b.sp.isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Geometry.fieldOffset (g : Geometry p b) (h : i < 6) :
    (b.field p i).toNat = (b.stage p).toNat + (16+i*8) := g.stageOffset (by omega)

theorem Geometry.fieldInside (g : Geometry p b) (h : i < 6) :
    inside (b.stack p) (b.field p i) 8 := by
  have a := g.facts
  have := a.stage
  have := a.fp
  have := a.stop
  have := a.room
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + (writable p+p.stack)
  rw [g.fieldOffset h]
  omega

theorem Geometry.fieldCall (g : Geometry p b) (idx : i < 6) (bs : List UInt8) (len : bs.length ≤ 4) :
    DerDigits.EntryGeometry p (fieldKey p b i bs) := by
  have a := g.facts
  have f := g.fieldOffset idx
  have span : (b.stage p + 8).toNat = (b.stage p).toNat + 8 := g.stageOffset (off := 8) (by decide)
  have := a.stage
  have := a.fp
  have := a.stop
  have := a.room
  have := a.alignment
  have := b.sp.isLt
  have stack : (b.stackBase p).toNat + (writable p + p.stack) ≤ 2 ^ 64 := g.stackValid
  have output : ∀ v, (DerDigits.region (b.field p i) 8).Contains v → (b.stack p).Contains v := by
    intro v h
    have fit := g.fieldInside idx
    unfold inside at fit
    simp only [DerDigits.region,Region.Contains] at h ⊢
    omega
  constructor
  · simp only [fieldKey,DerDigits.region,Region.Valid]; omega
  · simp only [fieldKey,DerDigits.region,Region.Valid]; omega
  · simp only [fieldKey,DerDigits.region,Region.Valid]; omega
  · simp only [fieldKey,DerDigits.region,Region.Valid,a.start]; omega
  · exact g.parserValid
  · change (b.stage p + 8).toNat % 8 = 0
    omega
  · exact a.alignment
  · change (b.field p i).toNat % 8 = 0
    omega
  · intro v h j
    simp only [fieldKey,DerDigits.region,Region.Contains] at h j
    omega
  · intro v h j
    simp only [fieldKey,DerDigits.region,Region.Contains] at h j
    omega
  · intro v h j
    simp only [fieldKey,DerDigits.region,Region.Contains,a.start] at h j
    omega
  · exact fun v h => g.stackImage.2 v (output v h)
  · intro v h j
    apply g.stackImage.1 v (output v h)
    have resume := g.resumeInside
    unfold inside at resume
    simp only [fieldKey,DerDigits.region,Region.Contains] at j ⊢
    omega

end Quic.DerTime.Registered
