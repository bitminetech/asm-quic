import Expected.QuicRecvPNBaseline

namespace Quic.RecvPN

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Linked (addr retPC)

theorem addrNat {r : Region} {i : Nat} (nonwrap : r.Valid) (bound : i < r.size) :
    (addr r.base i).toNat = r.base.toNat + i := by
  unfold Region.Valid at nonwrap
  unfold addr
  have lim : i < 2^64 := by omega
  have lim' : r.base.toNat + i < 2^64 := by omega
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt lim, Nat.mod_eq_of_lt lim']

theorem regionAt {r : Region} {i : Nat} (nonwrap : r.Valid) (bound : i < r.size) :
    r.Contains (addr r.base i) := by
  unfold Region.Contains
  rw [addrNat nonwrap bound]
  omega

theorem fitsAt {r : Region} {i n : Nat} (nonwrap : r.Valid)
    (nonzero : 0 < n) (bound : i + n ≤ r.size) : Fits r (addr r.base i) n := by
  unfold Fits
  rw [addrNat nonwrap (by omega)]
  omega

theorem adjacentAdd (base : Address) (a b : Nat) :
    addr (addr base a) b = addr base (a + b) := by
  simp [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem codeValid {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) (r : Region) (inCode : r ∈ codeRegions l) :
    r.Valid := g.valid _ (List.mem_append.mpr (Or.inr inCode))

theorem callerDisjoint {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {r : Region} (inCode : r ∈ codeRegions l) :
    (callerRegion l).Disjoint r := by
  have rest := (List.pairwise_cons.mp g.separate).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  exact (List.pairwise_cons.mp rest).1 _ inCode

theorem codeNotReturn {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {r : Region} (inCode : r ∈ codeRegions l) {a : Address}
    (inside : r.Contains a) : a ≠ retPC l := by
  intro h
  rw [h] at inside
  exact callerDisjoint g inCode _ g.continuation inside

theorem receiverNotReturn {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {off : Nat} (inCode : off < (Linked.recvCode p).bytes.length) :
    addr l.actualEntry off ≠ retPC l := by
  let r : Region := ⟨l.actualEntry, (Linked.recvCode p).bytes.length⟩
  have member : r ∈ codeRegions l := by simp [r, codeRegions]
  exact codeNotReturn g member (regionAt (codeValid g r member) inCode)

theorem stackPayloadFits {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {off width : Nat} (positive : 0 < width)
    (bound : off + width ≤ privateStackSize p) :
    Fits (localStack p sp) (addr (localStack p sp).base off) width := by
  have valid : (stackRegion p sp).Valid := g.valid _ (by simp)
  have localValid : (localStack p sp).Valid := by
    change (stackRegion p sp).base.toNat + privateStackSize p ≤ 2^64
    change (stackRegion p sp).base.toNat + (privateStackSize p + p.stack) ≤ 2^64 at valid
    omega
  exact fitsAt localValid positive bound

theorem stackDisjointCode {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {r : Region} (inCode : r ∈ codeRegions l) :
    (stackRegion p sp).Disjoint r := by
  have rest := (List.pairwise_cons.mp g.separate).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  exact (List.pairwise_cons.mp rest).1 _ (List.mem_cons_of_mem _ inCode)

theorem spaceDisjointCode {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {r : Region} (inCode : r ∈ codeRegions l) :
    b.space.Disjoint r :=
  (List.pairwise_cons.mp g.separate).1 _ (by simp [inCode])

theorem stackByteApart {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {r : Region} (member : r ∈ codeRegions l)
    {off width : Nat} (fit : off + width ≤ privateStackSize p) {a : Nat}
    (active : a < r.size) :
    ∀ j < width, addr r.base a ≠ addr (localStack p sp).base (off + j) := by
  intro j hj eq
  have fits : off + j < (stackRegion p sp).size := by
    change off + j < privateStackSize p + p.stack
    omega
  have within := regionAt (g.valid (stackRegion p sp) (by simp)) fits
  have atCode := regionAt (codeValid g r member) active
  apply stackDisjointCode g member _ within
  exact eq ▸ atCode

theorem relativeOffset (base : Address) {off : Nat} (bound : off < 2^64) :
    (addr base off - base).toNat = off := by
  unfold addr
  have h : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem recoverAddress (base p : Address) : addr base (p - base).toNat = p := by
  unfold addr
  rw [BitVec.ofNat_toNat]
  bv_omega

theorem addressOutside {r : Region} (valid : r.Valid) {p : Address} (away : ¬ r.Contains p) :
    r.size ≤ (p - r.base).toNat := by
  apply Nat.le_of_not_gt
  intro small
  exact away ((recoverAddress r.base p) ▸ regionAt valid small)

theorem recvInsertDisjoint {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) :
    (⟨l.actualEntry, (Linked.recvCode p).bytes.length⟩ : Region).Disjoint
      ⟨Linked.insertEntry l, (Linked.insertCode p).bytes.length⟩ := by
  have rest := (List.pairwise_cons.mp g.separate).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  exact (List.pairwise_cons.mp rest).1 _ (by simp)

theorem recvRemoveDisjoint {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) :
    (⟨l.actualEntry, (Linked.recvCode p).bytes.length⟩ : Region).Disjoint
      ⟨Linked.removeEntry l, (Linked.removeCode p).bytes.length⟩ := by
  have rest := (List.pairwise_cons.mp g.separate).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  exact (List.pairwise_cons.mp rest).1 _ (by simp)

theorem insertRemoveDisjoint {p : Profile} {l : Load p} {b : Layout} {sp : Address}
    (g : Geometry l b sp) :
    (⟨Linked.insertEntry l, (Linked.insertCode p).bytes.length⟩ : Region).Disjoint
      ⟨Linked.removeEntry l, (Linked.removeCode p).bytes.length⟩ := by
  have rest := (List.pairwise_cons.mp g.separate).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  have rest := (List.pairwise_cons.mp rest).2
  exact (List.pairwise_cons.mp rest).1 _ (by simp)

end Quic.RecvPN
