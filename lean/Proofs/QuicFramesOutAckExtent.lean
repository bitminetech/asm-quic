import Proofs.QuicFramesOutAckData
import Proofs.QuicFramesOutPendingGeometry

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address}

theorem Geometry.childDepth (g : Geometry p b) :
    depth p ≤ (b.fp p).toNat := by
  have bound := g.below
  unfold writable at bound
  rw [g.fp_nat];omega

theorem Geometry.childBase (g : Geometry p b) {w : Nat} (size : w+p.stack ≤ depth p) :
    (childSP p b - BitVec.ofNat 64 w).toNat = (b.fp p).toNat - (w+p.stack) := by
  have bound := g.childDepth
  have top : (childSP p b).toNat = (b.fp p).toNat-p.stack := g.nested_sp
  have number : (BitVec.ofNat 64 w).toNat = w := by
    have := BitVec.isLt (b.fp p)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,top,number];omega),top,number]
  omega

theorem Geometry.childSlice (g : Geometry p b) {w : Nat} (size : w+p.stack ≤ depth p) :
    inside (b.scratch p) (childSP p b - BitVec.ofNat 64 w) (w+p.stack) := by
  have bound := g.childDepth
  simp only [inside,Buffers.scratch,g.childBase size,g.child_nat,writable]
  omega

theorem Geometry.sharedRegion (g : Geometry p b) {i n : Nat} (fit : i+n ≤ 96) (pos : 0 < n) :
    inside (b.scratch p) (scratchAt p b i) n :=
  g.frameWord (by cases p <;> simp only [sharedOffset,frame] <;> omega) pos

theorem ackDepth (p : Profile) : AckFrame.Registered.writable p + p.stack ≤ depth p := by
  cases p <;> decide

theorem Geometry.ackStack (g : Geometry p b) (r : Address) :
    inside (b.scratch p) ((ackBuffers p b r).stack p).base ((ackBuffers p b r).stack p).size :=
  g.childSlice (ackDepth p)

theorem Geometry.ackStackEnd (g : Geometry p b) (r : Address) :
    ((ackBuffers p b r).stack p).base.toNat + ((ackBuffers p b r).stack p).size =
      (b.fp p).toNat := by
  change (childSP p b - BitVec.ofNat 64 (AckFrame.Registered.writable p)).toNat +
    (AckFrame.Registered.writable p + p.stack) = _
  rw [g.childBase (ackDepth p)]
  exact Nat.sub_add_cancel (Nat.le_trans (ackDepth p) g.childDepth)

theorem Geometry.ackOut (g : Geometry p b) :
    inside (b.scratch p) (scratchAt p b 24) 8 := g.sharedWord (by decide)

theorem Geometry.ackIn (g : Geometry p b) :
    inside (b.scratch p) (scratchAt p b 0) 24 := g.sharedRegion (by decide) (by decide)

theorem Geometry.ackInOut (g : Geometry p b) (r : Address) :
    (ackBuffers p b r).input.Disjoint (ackBuffers p b r).output := by
  intro v h k
  change (scratchAt p b 0).toNat ≤ v.toNat ∧ v.toNat < (scratchAt p b 0).toNat+24 at h
  change (scratchAt p b 24).toNat ≤ v.toNat ∧ v.toNat < (scratchAt p b 24).toNat+8 at k
  rw [g.sharedNat (by decide)] at h k
  omega

theorem Geometry.ackLower (g : Geometry p b) {i n : Nat} (hi : i ≤ 88) (r : Address) :
    (Region.mk (scratchAt p b i) n).Disjoint ((ackBuffers p b r).stack p) := by
  intro v h k
  have lo : (scratchAt p b i).toNat ≤ v.toNat := h.1
  rw [g.sharedNat hi] at lo
  have top := k.2
  rw [g.ackStackEnd r] at top
  omega

theorem Geometry.ackScratch (g : Geometry p b) (r : Address) :
    inside (b.scratch p) ((ackBuffers p b r).scratch p).base ((ackBuffers p b r).scratch p).size := by
  have h := g.ackStack r
  exact ⟨h.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _) h.2⟩

end Quic.FramesOut.Registered
