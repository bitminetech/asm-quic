import Proofs.QuicFrameAckDecoderLink
import Proofs.QuicFrameAckAccess

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)
open Quic.Put24.Contract (Load)
open Quic.StreamLost.Linked (Incoming)
open Quic.Lookup (atByte Holds Loan)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

variable {p : Profile} {b : Buffers} {v : Address} {i : Nat}

namespace Geometry

theorem childEnd (g : Geometry p b) :
    (childSP p b).toNat + p.stack = (b.fp p).toNat := by
  rw [childSP,g.nested_sp]
  have bound := g.below
  have := g.fp_nat
  unfold writable depth at bound
  omega

theorem linkSlot (g : Geometry p b) :
    inside (b.scratch p) (childSP p b) p.stack := by
  have endPos := g.childEnd
  have below := g.below
  simp only [inside,Buffers.scratch,g.stack_nat,g.fp_nat,writable,depth] at *
  omega

theorem cellAligned (g : Geometry p b) (fit : i+8 ≤ frame p) (al : i%8 = 0) :
    (cell p b i).toNat%8 = 0 := by
  have pos : (cell p b i).toNat = (b.fp p).toNat+i :=
    offset_nat g.frameValid fit (by decide)
  have := g.fp_aligned
  omega

theorem sharedFit (p : Profile) {d n : Nat} (fit : d+n ≤ 128) :
    sharedOffset p + d + n ≤ frame p := by
  cases p <;> simp only [sharedOffset,frame] <;> omega

theorem sharedPos (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 128) :
    (scratchAt p b d).toNat = (b.fp p).toNat + (sharedOffset p+d) :=
  offset_nat g.frameValid (sharedFit _ fit) (by decide)

theorem sharedAligned (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 128) (al : d%8 = 0) :
    (scratchAt p b d).toNat%8 = 0 :=
  g.cellAligned (sharedFit _ fit) (by cases p <;> simp only [sharedOffset] <;> omega)

theorem sharedHit (g : Geometry p b) {d n : Nat} (fit : d+n ≤ 128) (pos : 0 < n) :
    inside (b.scratch p) (scratchAt p b d) n :=
  g.frameWord (sharedFit _ fit) pos

end Geometry

namespace TripleSite
variable (j : TripleSite)

theorem boundsRead (g : Geometry p b) (i : Nat) :
    reads p b (j.args p b i).bounds 16 ∧ (j.args p b i).bounds.toNat%8 = 0 := by
  cases j
  · exact ⟨g.requestRead (d := 24) (by decide) (by decide),g.requestAlign (d := 24) (by decide) (by decide)⟩
  · exact ⟨.inr (.inr (.inr (.inr (g.frameRead (Geometry.sharedFit p (d := 0)
      (by decide)) (by decide))))),g.sharedAligned (d := 0) (by decide) (by decide)⟩

theorem boundsValid (g : Geometry p b) (i : Nat) : (j.args p b i).header.Valid := by
  cases j
  · exact subvalid g.args (inside_offset g.args (d := 24) (w := 16)
      (by change 24+16 ≤ 40;decide) (by decide))
  · exact subvalid g.scratch (g.sharedHit (d := 0) (n := 16) (by decide) (by decide))

theorem resultValid (g : Geometry p b) (i : Nat) :
    (j.args p b i).result.Valid ∧ (j.args p b i).output.toNat%8 = 0 := by
  cases j
  · exact ⟨subvalid g.workspace (g.workHit (d := 64) (n := 32) (by decide) (by decide)),
      g.workAligned (d := 64) (by decide) (by decide)⟩
  · exact ⟨subvalid g.scratch (g.sharedHit (d := 16) (n := 32) (by decide) (by decide)),
      g.sharedAligned (d := 16) (by decide) (by decide)⟩

theorem resultAccess (g : Geometry p b) (h : (j.args p b i).result.Contains v) :
    Writable p b v ∧ Readable p b v := by
  cases j
  · have hit := submem (g.workHit (d := 64) (n := 32) (by decide) (by decide)) h
    exact ⟨.inr (.inl hit),.inr (.inr (.inr (.inl hit)))⟩
  · have hit := submem (g.sharedHit (d := 16) (n := 32) (by decide) (by decide)) h
    exact ⟨.inr (.inr (.inr hit)),.inr (.inr (.inr (.inr (submem (Geometry.scratchStack p b) hit))))⟩

theorem inputs (g : Geometry p b) {r : Region}
    (mem : r ∈ [(j.args p b i).bytes,(j.args p b i).header,(j.args p b i).stack p])
    (h : r.Contains v) : Readable p b v ∧ ¬ (j.args p b i).result.Contains v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨.inr (.inr (.inl h)),fun hw => (g.protectedRead (r := b.input)
      (by simp) h).notWritable (j.resultAccess g hw).1⟩
  · cases j
    · have hit := submem (inside_offset g.args (d := 24) (w := 16)
        (by change 24+16 ≤ 40;decide) (by decide)) h
      exact ⟨.inr (.inl hit),fun hw => (g.protectedRead (by simp) hit).notWritable
        (TripleSite.header.resultAccess g hw).1⟩
    · have hit := submem (g.sharedHit (d := 0) (n := 16) (by decide) (by decide)) h
      refine ⟨.inr (.inr (.inr (.inr (submem (Geometry.scratchStack p b) hit)))),?_⟩
      intro hw
      change (Region.mk (scratchAt p b 0) 16).Contains v at h
      change (Region.mk (scratchAt p b 16) 32).Contains v at hw
      simp only [Region.Contains,g.sharedPos (d := 0) (by decide),
        g.sharedPos (d := 16) (by decide)] at h hw
      omega
  · have hit := submem (Geometry.scratchStack p b) (submem g.linkSlot h)
    refine ⟨.inr (.inr (.inr (.inr hit))),?_⟩
    intro hw
    cases j
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) _ hit
        (submem (g.workHit (d := 64) (n := 32) (by decide) (by decide)) hw)
    · change (Region.mk (childSP p b) p.stack).Contains v at h
      change (Region.mk (scratchAt p b 16) 32).Contains v at hw
      simp only [Region.Contains,g.sharedPos (d := 16) (by decide),g.childEnd] at h hw
      omega

end TripleSite
end Quic.FrameAck.Registered
