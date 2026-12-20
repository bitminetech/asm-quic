import Proofs.QuicStreamFrameWire

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamRead (address snapshot)

def UpdatedPacket (b : Buffers) (fit : representable b.q) (m t : Bytes) :=
  ∀ i < 160, packetAt b (byteView t) i =
    (Result.sent (plan b.q fit) []).packet b.q (packetAt b (byteView m)) i

structure Published (p : Profile) (b : Buffers) (fit : representable b.q) (m t : Bytes) : Prop where
  wire : Emitted p b fit m t
  packet : UpdatedPacket b fit m t

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m t u : Bytes}

theorem Published.preserve (h : Published p b fit m t) (g : Geometry p b)
    (same : ∀ v : Address, ¬ (b.scratch p).Contains v → u v.toNat = t v.toNat) :
    Published p b fit m u := by
  refine ⟨h.wire.preserve g (fun v _ => same v),?_⟩
  intro i hi
  have hit := g.recordHit hi
  have away : ¬ (b.scratch p).Contains (address b.packet i) := fun scratch =>
    (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) _ hit
      (Quic.StreamFree.Registered.submem (Geometry.scratchStack _ _) scratch)
  exact (congrArg UInt8.toBitVec (same _ away)).trans (h.packet i hi)

theorem Published.success (h : Published p b fit m t) : (answer b m).status = 0 := by
  obtain ⟨_,out,_⟩ := h.wire.sent
  rw [out];rfl

theorem Published.report (h : Published p b fit m t) (g : Geometry p b)
    (stores : u = reported b t (lengthValue b.q fit) (frameSize b.q fit)) :
    Effect p b m u (answer b m) := by
  subst u
  obtain ⟨wire,result,size,view⟩ := h.wire.sent
  rw [result]
  have stable (v : Address) (hit : b.wire.Contains v) :=
    g.outsideReport (m := t) (x := lengthValue b.q fit) (y := frameSize b.q fit)
      (v := v) (g.countWire v hit)
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    have same := g.outsideReport (m := t) (x := lengthValue b.q fit) (y := frameSize b.q fit)
      (v := address b.packet i) (g.countRecord _ (g.recordHit hi))
    exact (congrArg UInt8.toBitVec same).trans (h.packet i hi)
  · intro _
    have fields := g.countWords t (lengthValue b.q fit) (frameSize b.q fit)
    rw [wireSizeWord,← size] at fields
    rw [wireSizeWord,← size]
    exact fields
  · rintro _ _ eq
    cases eq
    refine Eq.trans ?_ view
    unfold snapshot
    apply List.map_congr_left
    intro i hi
    rw [wireAddress]
    have := List.mem_range.mp hi
    have := payloadCount h.wire.reach
    unfold wireSize at size
    exact stable _ (g.wireHit (i := b.q.start+i) (by omega))
  · intro i hi guard
    have ok : i < b.q.start ∨ b.q.start + wireSize b.q fit ≤ i := by
      rw [← size]
      exact guard.imp_right And.right
    exact congrArg UInt8.toBitVec ((stable _ (g.wireHit hi)).trans (h.wire.kept i hi ok))
  · intro v away
    exact (g.outsideReport away.2.2.1).trans (h.wire.outside v away)
  · exact fun bad => (bad rfl).elim

end Quic.StreamFrame.Registered
