import Proofs.QuicAckFrameStack
import Proofs.QuicStreamFreeView
import Expected.QuicAckFrameData

namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {x : Input}

def Stable (p : Profile) (b : Buffers) (mem m : Bytes) :=
  ∀ v : Address, untouched p b v → mem v.toNat = m v.toNat

theorem Geometry.borrowedSafe (g : Geometry p b) {r : Region}
    (which : r ∈ [b.input,b.record]) {v} (hit : r.Contains v) : untouched p b v :=
  ⟨g.borrowed _ which _ (by simp) _ hit, g.borrowed _ which _ (by simp) _ hit,
    fun w => g.borrowed _ which (b.stack p) (by simp) _ hit
      (submem (Geometry.scratchStack p b) w)⟩

structure Word (p : Profile) (b : Buffers) (mem : Bytes) (v w : Address) : Prop where
  scope : reads p b v 8
  fit : v.toNat + 8 ≤ 2^64
  align : v.toNat % 8 = 0
  value : wordAt mem v = w

theorem borrowWord {r : Region} {d w : Nat}
    (g : Geometry p b) (f : Stable p b mem m)
    (which : r ∈ [b.input,b.record]) (al : r.base.toNat % 8 = 0)
    (fit : d + 8 ≤ r.size) (align : d % 8 = 0)
    (value : readLE m (r.base.toNat+d) 8 = w) :
    Word p b mem (r.base + BitVec.ofNat 64 d) (BitVec.ofNat 64 w) := by
  have ok : r.Valid := g.valid _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which; rcases which with rfl|rfl <;> simp [Buffers.regions])
  have within := inside_offset ok fit (by decide)
  have nat := offset_nat ok fit (by decide)
  refine ⟨?_,subvalid ok within,by omega,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl|rfl
    · exact .inr (.inl within)
    · exact .inl within
  · rw [wordAt,nat,← value]
    apply congrArg (BitVec.ofNat 64)
    apply readLE_agree
    intro i hi
    have pos := offset_nat ok (d := d+i) (w := 1) (by omega) (by decide)
    have sm := f (r.base + BitVec.ofNat 64 (d+i)) (g.borrowedSafe which (by
      unfold Region.Contains
      rw [pos]
      omega))
    rw [pos,← Nat.add_assoc] at sm
    exact sm

namespace Inputs
variable (h : Inputs b m x) (g : Geometry p b) (f : Stable p b mem m)
include h g f

theorem startWord :
    Word p b mem (b.request + 0) (BitVec.ofNat 64 (x.start)) := by
  exact borrowWord (r := b.input) (d := 0) g f (by simp) g.requestAlign (by simp [Buffers.input]) (by decide)
    h.start

theorem clockWord :
    Word p b mem (b.request + 8) (BitVec.ofNat 64 (x.now)) := by
  exact borrowWord (r := b.input) (d := 8) g f (by simp) g.requestAlign (by simp [Buffers.input]) (by decide)
    h.clock

theorem spaceWord :
    Word p b mem (b.request + 16) (BitVec.ofNat 64 (x.space)) := by
  exact borrowWord (r := b.input) (d := 16) g f (by simp) g.requestAlign (by simp [Buffers.input]) (by decide)
    h.space

theorem receivedWord :
    Word p b mem (b.space + 32) (BitVec.ofNat 64 (x.received)) := by
  exact borrowWord (r := b.record) (d := 32) g f (by simp) g.spaceAlign (by simp [Buffers.record]) (by decide)
    h.received

theorem countWord :
    Word p b mem (b.space + 72) (BitVec.ofNat 64 (x.rest.length + 1)) := by
  exact borrowWord (r := b.record) (d := 72) g f (by simp) g.spaceAlign (by simp [Buffers.record]) (by decide)
    h.count

theorem rangeWords {i : Nat} {r : Interval}
    (lookup : (x.first :: x.rest)[i]? = some r) :
    Word p b mem (b.space + BitVec.ofNat 64 (80+16*i)) (BitVec.ofNat 64 r.low.val) ∧
    Word p b mem (b.space + BitVec.ofNat 64 (88+16*i)) (BitVec.ofNat 64 r.high.val) := by
  have lt := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [List.length_cons] at lt
  have := h.valid.count
  exact ⟨borrowWord (r := b.record) (d := 80+16*i) g f (by simp) g.spaceAlign
    (by change _ ≤ 496; omega) (by omega) (h.ranges _ _ lookup).1,
    borrowWord (r := b.record) (d := 88+16*i) g f (by simp) g.spaceAlign
    (by change _ ≤ 496; omega) (by omega) (h.ranges _ _ lookup).2⟩

end Inputs

end Quic.AckFrame.Registered
