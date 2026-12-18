import Proofs.QuicCertExtsWorkspace

namespace Quic.CertExts.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

variable {p : Profile} {b : Buffers} {l : Load p} {d : Calls p}

theorem Resolved.sub (r : Resolved l d b) (g : Geometry p b) (j : Site) :
    ∃ sub : Load p,
      sub.linkedEntry = DerNext.address (DerNext.linkedEntry p) (DerNext.prefixSize p) ∧
      sub.linkedCall ∈ DerNext.linkedCalls p ∧
      sub.actualEntry = DerNext.address b.derEntry (DerNext.prefixSize p) ∧
      sub.actualCall = (d.der j).actualCall := by
  let x := d.der j
  let n := DerNext.prefixSize p
  have valid := g.parserValid
  have left : (DerNext.address b.derEntry n).toNat = b.derEntry.toNat + n :=
    offset_nat valid (d := n) (w := 1) (by
      change n + 1 ≤ n + DerNext.imageExtent p
      have : 0 < DerNext.imageExtent p := by cases p <;> decide
      omega) (by decide)
  have right : (DerNext.address (DerNext.linkedEntry p) n).toNat =
      (DerNext.linkedEntry p).toNat + n := by
    unfold n
    cases p <;> decide +kernel
  have id : b.derEntry = DerNext.linkedEntry p + x.slide := by
    rw [r.child j,(d.der j).entryIdentity,r.parser]
  have noWrap := (d.der j).entryNoWrap
  rw [← r.child j,r.parser] at noWrap
  refine ⟨⟨DerNext.address (DerNext.linkedEntry p) n,x.linkedCall,x.slide,
    DerNext.address b.derEntry n,x.actualCall,?_,x.callIdentity,x.pageSlide,x.elfFixed,
    ?_,x.callNoWrap,x.displacement + BitVec.ofNat 64 n,?_⟩,rfl,(r.identity j).2,rfl,rfl⟩
  · unfold DerNext.address
    rw [id]
    ac_rfl
  · rw [left,right]
    unfold x
    omega
  · rw [← BitVec.add_assoc,x.linkedTarget]
    unfold x
    rw [r.parser]
    rfl

theorem Geometry.returnMember (g : Geometry p b) (j : Site) :
    (b.code p).Contains (b.resume p j) := by
  have h := g.resumeInside j
  unfold inside at h
  unfold Region.Contains
  split at h <;> omega

theorem Geometry.returnOutside (g : Geometry p b) (j : Site) :
    ¬ (DerNext.region (DerNext.address b.derEntry (DerNext.prefixSize p))
      (DerNext.imageExtent p)).Contains (b.resume p j) := by
  have dis : (b.code p).Disjoint (b.parser p) :=
    List.pairwise_iff_getElem.mp g.apart 2 3 (by change 2 < 5; decide) (by change 3 < 5; decide) (by decide)
  have start := offset_nat g.parserValid (d := DerNext.prefixSize p) (w := 1) (by
    have : 0 < DerNext.imageExtent p := by cases p <;> decide
    simp only [Buffers.parser]
    omega) (by decide)
  intro h
  apply dis _ (g.returnMember j)
  simp only [Region.Contains,DerNext.region,DerNext.address,Buffers.parser] at start h ⊢
  omega

theorem Geometry.policyMember (g : Geometry p b) :
    (b.code p).Contains (b.policyResume p) := by
  have h := g.policyInside
  unfold inside at h
  unfold Region.Contains
  split at h <;> omega

theorem Geometry.policyOutside (g : Geometry p b) :
    ¬ (b.policy p).Contains (b.policyResume p) := by
  have dis : (b.code p).Disjoint (b.policy p) :=
    List.pairwise_iff_getElem.mp g.apart 2 4 (by change 2 < 5; decide) (by change 4 < 5; decide) (by decide)
  exact dis _ g.policyMember

theorem Geometry.countInside (g : Geometry p b) : inside (b.stack p) (b.stage p) 8 := by
  have h := (g.slotInside (off := 0) (n := 8) (by decide) (by decide)).2
  simpa [Buffers.slot] using h

theorem Geometry.derWrite (g : Geometry p b) {j : Nat} (hi : j < 3) :
    inside (b.scratch p) (DerNext.address (b.slot p 16) (8*j)) 8 := by
  have h := (g.slotInside (off := 16+8*j) (n := 8) (by omega) (by decide)).1
  rwa [Buffers.slot,BitVec.ofNat_add,←BitVec.add_assoc] at h

theorem Geometry.windowRead (g : Geometry p b) {i : Nat} (h : i < b.extent) :
    inside b.window (DerNext.address b.base i) 1 :=
  inside_offset g.window (d := i) (w := 1) h (by decide)

theorem Geometry.borrowRead (g : Geometry p b) {n off j : Nat} (w : Within b off n) (h : j < n) :
    inside b.window (DerNext.address (b.base + BitVec.ofNat 64 off) j) 1 := by
  have := w.fits
  have ok := g.windowRead (i := off+j) (by omega)
  rwa [DerNext.address,BitVec.ofNat_add,← BitVec.add_assoc] at ok

theorem Geometry.oidRead (g : Geometry p b) {j : Nat} (h : j < 3) :
    inside (b.stack p) (ExtUnderstood.address (b.slot p 64) j) 1 := by
  have ok := (g.slotInside (off := 64+j) (n := 1) (by omega) (by decide)).2
  rwa [Buffers.slot,BitVec.ofNat_add,← BitVec.add_assoc] at ok

theorem slice_eq (read : Address → BitVec 8) (v : Address) (bs : List UInt8)
    (h : ∀ i (hi : i < bs.length), read (v + BitVec.ofNat 64 i) = bs[i].toBitVec) :
    DerNext.slice read v bs.length = bs := by
  induction bs generalizing v with
  | nil => rfl
  | cons b rest ih =>
    rw [List.length_cons,DerNext.slice]
    have head := h 0 (by simp)
    change read (v + 0#64) = b.toBitVec at head
    rw [BitVec.add_zero] at head
    rw [head,ih]
    · simp
    · intro i hi
      have k := h (i+1) (by simp [hi])
      rw [show v+1+BitVec.ofNat 64 i = v + BitVec.ofNat 64 (i+1) by
        rw [Nat.add_comm i 1,BitVec.ofNat_add,← BitVec.add_assoc]; rfl]
      exact k

end Quic.CertExts.Registered
