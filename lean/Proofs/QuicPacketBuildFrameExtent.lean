import Expected.QuicPacketBuildFrameLayout
import Proofs.QuicPacketBuildNested
import Proofs.QuicPacketBuildBranch
import Proofs.QuicPacketBuildWire

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)

variable {p : Profile} {b : Buffers} {n : Nat}
variable {r : Address} {targets : FrameTargets}

theorem Geometry.sharedFit (p : Profile) {i : Nat} (hi : i ≤ 32) :
    sharedOffset p + i + 8 ≤ frame p := by
  cases p <;> simp only [sharedOffset,frame] <;> omega

theorem Geometry.sharedWord (g : Geometry p b) {i : Nat} (hi : i ≤ 32) :
    inside (b.scratch p) (scratchAt p b i) 8 :=
  g.frameWord (Geometry.sharedFit p hi) (by decide)

theorem Geometry.sharedAlign (g : Geometry p b) {i : Nat} (hi : i ≤ 32) (al : i%8 = 0) :
    (scratchAt p b i).toNat%8 = 0 :=
  g.cellAlign (Geometry.sharedFit p hi) (by cases p <;> simp only [sharedOffset] <;> omega)

theorem Geometry.sharedNat (g : Geometry p b) {i : Nat} (hi : i ≤ 32) :
    (scratchAt p b i).toNat = (b.fp p).toNat + (sharedOffset p + i) :=
  offset_nat g.frameValid (Geometry.sharedFit p hi) (by decide)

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

theorem Geometry.sharedRegion (g : Geometry p b) {i n : Nat} (fit : i+n ≤ 40) (pos : 0 < n) :
    inside (b.scratch p) (scratchAt p b i) n :=
  g.frameWord (by cases p <;> simp only [sharedOffset,frame] <;> omega) pos

theorem framesDepth (p : Profile) : FramesOut.Registered.writable p + p.stack ≤ depth p :=
  Nat.le_of_eq (Nat.add_comm _ _)

theorem Geometry.framesStack (g : Geometry p b) :
    let w := (frameBuf p b n r targets).stack p
    inside (b.scratch p) w.base w.size :=
  g.childSlice (framesDepth p)

theorem Geometry.framesStackEnd (g : Geometry p b) :
    let w := (frameBuf p b n r targets).stack p
    w.base.toNat + w.size = (b.fp p).toNat := by
  change (childSP p b - BitVec.ofNat 64 (FramesOut.Registered.writable p)).toNat +
    (FramesOut.Registered.writable p + p.stack) = _
  rw [g.childBase (framesDepth p)]
  exact Nat.sub_add_cancel (Nat.le_trans (framesDepth p) g.childDepth)

theorem Geometry.framesIn (g : Geometry p b) :
    inside (b.scratch p) (scratchAt p b 0) 24 := g.sharedRegion (by decide) (by decide)

theorem Geometry.framesOut (g : Geometry p b) :
    inside (b.scratch p) (scratchAt p b 24) 8 := g.sharedWord (by decide)

theorem Geometry.framesInOut (g : Geometry p b) :
    (frameBuf p b n r targets).args.Disjoint (frameBuf p b n r targets).counts := by
  intro v h k
  have stop : v.toNat < (scratchAt p b 0).toNat+24 := h.2
  have start : (scratchAt p b 24).toNat ≤ v.toNat := k.1
  rw [g.sharedNat (by decide)] at stop start
  omega

theorem Geometry.framesLower (g : Geometry p b) {i len : Nat} (hi : i ≤ 32) :
    (Region.mk (scratchAt p b i) len).Disjoint ((frameBuf p b n r targets).stack p) := by
  intro v h k
  have lo : (scratchAt p b i).toNat ≤ v.toNat := h.1
  rw [g.sharedNat hi] at lo
  have top := k.2
  rw [g.framesStackEnd] at top
  omega

theorem Geometry.framesScratch (g : Geometry p b) :
    let w := (frameBuf p b n r targets).scratch p
    inside (b.scratch p) w.base w.size := by
  have h := g.framesStack (r := r) (n := n) (targets := targets)
  exact ⟨h.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _) h.2⟩

end Quic.PacketBuild.Registered
