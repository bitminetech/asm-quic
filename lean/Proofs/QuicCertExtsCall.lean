import Proofs.QuicCertExtsBinding
import Expected.QuicCertExtsLayout

namespace Quic.CertExts.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
variable {p : Profile} {b : Buffers} {off : Nat}

def derKey (p : Profile) (b : Buffers) (j : Site) (off : Nat) (bs : List UInt8) : DerNext.Public :=
  ⟨b.derEntry,b.base + BitVec.ofNat 64 off,b.stage p,b.slot p 16,b.childSP p,b.resume p j,bs⟩

def policyKey (p : Profile) (b : Buffers) (bs : List UInt8) : ExtUnderstood.Public :=
  ⟨b.policyEntry,b.slot p 64,b.slot p 72,b.slot p 80,b.childSP p,b.policyResume p,bs⟩

structure Within (b : Buffers) (off n : Nat) : Prop where
  fits : off + n ≤ b.extent
  stop : b.base.toNat + off + n < 2^64

theorem Within.cursor {n : Nat} (h : Within b off n) :
    (b.base + BitVec.ofNat 64 off).toNat = b.base.toNat + off := by
  have := h.stop
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Within.segment {n i k : Nat} (h : Within b off n) (endBound : i+k ≤ n) :
    Within b (off+i) k := by
  obtain ⟨_,_⟩ := h
  constructor <;> omega

theorem Geometry.stageOffset (g : Geometry p b) (h : off < 1264) :
    (b.slot p off).toNat = (b.stage p).toNat + off := by
  have room := g.facts.stop
  have hi := b.sp.isLt
  unfold Buffers.slot
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Geometry.slotInside (g : Geometry p b) {n : Nat} (h : off+n ≤ 1264) (pos : 0 < n) :
    inside (b.scratch p) (b.slot p off) n ∧ inside (b.stack p) (b.slot p off) n := by
  obtain ⟨_,_,_,_,_,_,_⟩ := g.facts
  simp only [inside,Buffers.stack,Buffers.scratch,stackBudget,g.stageOffset (off := off) (by omega)]
  omega

theorem Geometry.slotMember (g : Geometry p b) {n : Nat} (h : off+n ≤ 1264)
    {v : Address} (mem : (Region.mk (b.slot p off) n).Contains v) :
    (b.stack p).Contains v := by
  have pos : 0 < n := by unfold Region.Contains at mem; dsimp only at mem; omega
  have fit := (g.slotInside h pos).2
  simp only [inside,Region.Contains] at fit mem ⊢
  omega

theorem Geometry.stackWindow (g : Geometry p b) : (b.stack p).Disjoint b.window :=
  g.separate _ (by simp [Buffers.writes]) _ (by simp [Buffers.inputs])

theorem Geometry.stackPolicy (g : Geometry p b) : (b.stack p).Disjoint (b.policy p) := by
  have h := (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1
  exact h _ (by simp [Buffers.images])

theorem Geometry.derAligned (g : Geometry p b) (j : Site) (bs : List UInt8)
    (h : Within b off bs.length) :
    DerNext.AlignedGeometry p (derKey p b j off bs) b.base (BitVec.ofNat 64 off) b.extent := by
  obtain ⟨_,_,_,_,_,_,align⟩ := g.facts
  have hi := b.sp.isLt
  have noWrap := h.stop
  have fit := h.fits
  have output := g.stageOffset (off := 16) (by decide)
  have dis : (b.code p).Disjoint (b.parser p) :=
    List.pairwise_iff_getElem.mp g.apart 2 3 (by change 2 < 5; decide) (by change 3 < 5; decide) (by decide)
  constructor
  · exact g.baseAlign
  · exact align
  · rfl
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact fit
  · exact g.valid b.window (by simp [Buffers.inputs])
  · simp only [DerNext.descriptor,derKey,DerNext.region,Region.Valid]; omega
  · exact g.parserValid
  · exact fun v m => g.stackWindow v (g.slotMember (off := 16) (n := 24) (by decide) m)
  · intro v m k
    simp only [DerNext.descriptor,derKey,DerNext.region,Region.Contains] at m k
    omega
  · exact fun v m => g.stackImage.2 v (g.slotMember (off := 16) (n := 24) (by decide) m)
  · apply dis
    have insidePC := g.resumeInside j
    simp only [inside,derKey,Region.Contains] at insidePC ⊢
    split at insidePC <;> omega

theorem Geometry.derCall (g : Geometry p b) (j : Site) (bs : List UInt8)
    (h : Within b off bs.length) :
    DerNext.EntryGeometry p (DerNext.suffixKey p (derKey p b j off bs)) := by
  obtain ⟨stackPC,_,_,_,_,_,align⟩ := g.facts
  have hi := b.sp.isLt
  have noWrap := h.stop
  have fit := h.fits
  have cursor := h.cursor
  have output := g.stageOffset (off := 16) (by decide)
  have code := g.parserValid
  have body : (b.derEntry + BitVec.ofNat 64 (DerNext.prefixSize p)).toNat =
      b.derEntry.toNat + DerNext.prefixSize p := by
    have pos : 0 < DerNext.imageExtent p := by cases p <;> decide
    simp only [Buffers.parser,Region.Valid] at code
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have stack := g.stackValid
  simp only [Buffers.stack,Buffers.parser,stackBudget,Region.Valid] at code stack
  constructor
  · simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Valid]; omega
  · simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Valid]; omega
  · simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Valid]; omega
  · simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Valid,stackPC]; omega
  · simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Valid,DerNext.address]; omega
  · exact align
  · change (b.slot p 16).toNat % 8 = 0
    omega
  · intro v m k
    apply g.stackWindow v (g.slotMember (off := 16) (n := 24) (by decide) m)
    simp only [DerNext.suffixKey,derKey,DerNext.region,Buffers.window,Region.Contains] at k ⊢
    omega
  · intro v m k
    simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Contains] at m k
    omega
  · intro v m k
    simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Contains,stackPC] at m k
    omega
  · intro v m k
    apply g.stackImage.2 v (g.slotMember (off := 16) (n := 24) (by decide) m)
    simp only [DerNext.suffixKey,derKey,DerNext.region,DerNext.address,Buffers.parser,Region.Contains] at k ⊢
    omega
  · intro v m k
    apply g.stackImage.1 v (g.slotMember (off := 16) (n := 24) (by decide) m)
    have ret := g.resumeInside j
    simp only [DerNext.suffixKey,derKey,DerNext.region,Region.Contains,inside] at ret k ⊢
    omega

theorem Geometry.policyCall (g : Geometry p b) (bs : List UInt8) (len : bs.length = 3) :
    ExtUnderstood.EntryGeometry p (policyKey p b bs) := by
  obtain ⟨stackPC,_,_,_,_,_,align⟩ := g.facts
  have hi := b.sp.isLt
  have oid := g.stageOffset (off := 64) (by decide)
  have n := g.stageOffset (off := 72) (by decide)
  have output := g.stageOffset (off := 80) (by decide)
  have stack := g.stackValid
  simp only [Buffers.stack,stackBudget,Region.Valid] at stack
  constructor
  · simp only [policyKey,ExtUnderstood.region,Region.Valid]; omega
  · simp only [policyKey,ExtUnderstood.region,Region.Valid]; omega
  · simp only [policyKey,ExtUnderstood.region,Region.Valid]; omega
  · simp only [policyKey,ExtUnderstood.region,Region.Valid,stackPC]; omega
  · exact g.policyValid
  · change (b.slot p 64).toNat % 8 = 0
    omega
  · change (b.slot p 72).toNat % 8 = 0
    omega
  · change (b.slot p 80).toNat % 8 = 0
    omega
  · intro v m k
    simp only [policyKey,ExtUnderstood.region,Region.Contains] at m k
    omega
  · intro v m k
    simp only [policyKey,ExtUnderstood.region,Region.Contains] at m k
    omega
  · intro v m k
    simp only [policyKey,ExtUnderstood.region,Region.Contains,stackPC] at m k
    omega
  · exact fun v m => g.stackPolicy v (g.slotMember (off := 80) (n := 8) (by decide) m)
  · intro v m k
    apply g.stackImage.1 v (g.slotMember (off := 80) (n := 8) (by decide) m)
    have ret := g.policyInside
    simp only [policyKey,ExtUnderstood.region,Region.Contains,inside] at ret k ⊢
    omega

end Quic.CertExts.Registered
