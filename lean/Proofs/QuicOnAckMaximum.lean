import Proofs.QuicOnAckSpaceLink
import Proofs.QuicOnAckFields

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid wordAt subinside written wordPreserved)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {d : Nat} {v w : Address}

def SpaceID.ptr (k : SpaceID) (b : Buffers) := b.connection + k.offset
def largest (b : Buffers) (m : Bytes) := wordAt m (b.ranges+8)
def prior (b : Buffers) (m : Bytes) (k : SpaceID) := wordAt m (k.ptr b+16)

theorem Geometry.rangeHit (g : Geometry p b) (fit : d+8 ≤ b.rangeExtent) :
    inside b.pairs (b.ranges + BitVec.ofNat 64 d) 8 :=
  inside_offset g.pairs fit (by decide)

theorem Geometry.rangeAligned (g : Geometry p b) (fit : d+8 ≤ b.rangeExtent) (al : d%8 = 0) :
    (b.ranges + BitVec.ofNat 64 d).toNat%8 = 0 := by
  have pos : (b.ranges + BitVec.ofNat 64 d).toNat = b.ranges.toNat+d :=
    offset_nat g.pairs fit (by decide)
  have ar := g.aligned b.ranges (by simp)
  omega

theorem Geometry.priorHit (g : Geometry p b) (k : SpaceID) :
    inside b.state (k.ptr b+16) 8 := by
  unfold SpaceID.ptr
  rw [BitVec.add_assoc]
  cases k
  · exact g.connHit (d := 360) (by decide) (by decide)
  · exact g.connHit (d := 856) (by decide) (by decide)
  · exact g.connHit (d := 1352) (by decide) (by decide)
  · exact g.connHit (d := 856) (by decide) (by decide)

theorem Geometry.priorAligned (g : Geometry p b) (k : SpaceID) :
    (k.ptr b+16).toNat%8 = 0 := by
  unfold SpaceID.ptr
  rw [BitVec.add_assoc]
  cases k
  · exact g.connAligned (d := 360) (by decide) (by decide)
  · exact g.connAligned (d := 856) (by decide) (by decide)
  · exact g.connAligned (d := 1352) (by decide) (by decide)
  · exact g.connAligned (d := 856) (by decide) (by decide)

theorem Installed.largest (h : Installed p b m t slots) (g : Geometry p b)
    (fit : 16 ≤ b.rangeExtent) : wordAt t (b.ranges+8) = Registered.largest b m :=
  sameWord g.pairs (g.rangeHit (d := 8) fit) fun _ hit => h.input g (r := b.pairs) (by simp) hit

theorem Installed.prior (h : Installed p b m t slots) (g : Geometry p b) (k : SpaceID) :
    wordAt t (k.ptr b+16) = Registered.prior b m k :=
  sameWord g.state (g.priorHit k) fun _ hit => h.arena g hit

theorem Installed.update (h : Installed p b m t slots) (g : Geometry p b)
    (hit : inside b.state v 8) (store : u = written t v w) :
    Installed p b (written m v w) u slots := by
  subst u
  refine ⟨?_,?_,h.aligned⟩
  · intro x away
    simp only [written,Quic.HeapAlloc.Write.apply,h.outside x away]
  · intro d value mem
    have loc := (h.aligned d value mem).1
    have apart := (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp)
    have lack : v.toNat+8 ≤ (cell p b d).toNat ∨ (cell p b d).toNat+8 ≤ v.toNat := by
      by_cases le : v.toNat ≤ (cell p b d).toNat
      · left
        apply Nat.le_of_not_gt; intro bad
        exact apart (cell p b d) (Quic.StreamFree.Registered.submem hit ⟨le,bad⟩)
          (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b)
            (Quic.StreamFree.Registered.submem loc ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < 8 by decide)⟩))
      right
      apply Nat.le_of_not_gt; intro bad
      exact apart v (Quic.StreamFree.Registered.submem hit ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < 8 by decide)⟩)
        (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b)
          (Quic.StreamFree.Registered.submem loc ⟨Nat.le_of_not_ge le,bad⟩))
    rw [wordPreserved _ _ _ _ lack,h.value _ _ mem]

end Quic.OnAck.Registered
