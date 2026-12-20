import Proofs.QuicStreamFramePair

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamRead (address snapshot)

def wireSize (q : Request) (fit : representable q) :=
  overhead q fit + (plan q fit).count

structure Emitted (p : Profile) (b : Buffers) (fit : representable b.q) (m t : Bytes) : Prop where
  reach : reachesReader b.q fit
  sent : ∃ wire, answer b m = .sent (plan b.q fit) wire ∧ wire.length = wireSize b.q fit ∧
    snapshot (byteView t) b.cursor wire.length = wire
  kept : ∀ i < b.wire.size, (i < b.q.start ∨ b.q.start + wireSize b.q fit ≤ i) →
    t (address b.output i).toNat = m (address b.output i).toNat
  outside : ∀ v : Address, untouched p b v → t v.toNat = m v.toNat

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m t u : Bytes}
    {saved slots : List (Nat × Address)}

theorem wireSizeWord (q : Request) (fit : representable q) :
    frameSize q fit = BitVec.ofNat 64 (wireSize q fit) := by
  rw [wireSize,BitVec.ofNat_add];rfl

theorem Filling.emitted (f : Filling p b fit m t saved slots (headerBytes b.q fit))
    (g : Geometry p b) : Emitted p b fit m t := by
  obtain ⟨prior,read,setup,_,ok,done⟩ := f.progress
  obtain ⟨xs,_,len,result,data⟩ := ok.success f.reach rfl
  have head : (headerBytes b.q fit).length = overhead b.q fit := header_length _ _ _
  have size : (headerBytes b.q fit ++ xs).length = wireSize b.q fit := by
    rw [List.length_append,head,len];rfl
  have cursor := (g.cursorSite f.reach).1
  have room : b.q.start + overhead b.q fit + (plan b.q fit).count ≤ b.q.start + b.q.room :=
    payloadCount f.reach
  refine ⟨f.reach,⟨headerBytes b.q fit ++ xs,result,size,?_⟩,?_,?_⟩
  · apply List.ext_getElem
    · simp [snapshot]
    intro i _ hi
    simp only [snapshot,List.getElem_map,List.getElem_range]
    change t (address b.cursor i).toNat = _
    by_cases first : i < (headerBytes b.q fit).length
    · rw [List.getElem_append_left first]
      exact done.data i first
    · have later : (headerBytes b.q fit).length ≤ i := by omega
      rw [List.getElem_append_right later]
      simp only [head]
      rw [size,wireSize] at hi
      have eq : (address b.cursor i).toNat = b.output.toNat + (b.q.start+i) := by
        rw [wireAddress]
        exact offset_nat g.wire (d := b.q.start+i) (w := 1)
          (by change _ ≤ b.q.start+b.q.room;omega) (by decide)
      rw [done.kept _ (.inr (by omega))]
      have pos : i-overhead b.q fit < (plan b.q fit).count := by omega
      have readAt := congrArg (fun ys : List UInt8 => ys[i-overhead b.q fit]?) data
      have addr : address (payloadBase b fit) (i-overhead b.q fit) = address b.cursor i := by
        rw [payloadBase,address_add,wireAddress, Nat.add_assoc,Nat.add_sub_of_le (by omega)]
      simp [snapshot,List.getElem?_eq_getElem,pos,addr,byteView,show i-overhead b.q fit < xs.length by omega] at readAt
      exact readAt
  · intro i hi away
    have pos : (address b.output i).toNat = b.output.toNat+i :=
      offset_nat g.wire (d := i) (w := 1) hi (by decide)
    unfold wireSize at away
    have miss : ¬ (payloadArea b fit).Contains (address b.output i) := by
      intro hit
      have lower := (g.payloadWithin f.reach hit).2
      have positive : 0 < (plan b.q fit).count := by
        simp only [Region.Contains,payloadArea] at hit
        omega
      have base : (payloadBase b fit).toNat = b.output.toNat + (b.q.start+overhead b.q fit) :=
        offset_nat g.wire (payloadCount f.reach) positive
      simp only [Region.Contains,payloadArea,base] at hit
      omega
    exact (done.kept _ (by omega)).trans ((ok.kept _ miss).trans (setup.bank.wire g (g.wireHit hi)))
  · intro v away
    exact f.untouched g v away.2.1 away.2.2.2

theorem Emitted.preserve (h : Emitted p b fit m t) (g : Geometry p b)
    (same : ∀ v : Address, ¬ b.record.Contains v → ¬ (b.scratch p).Contains v →
      u v.toNat = t v.toNat) : Emitted p b fit m u := by
  have wire (i : Nat) (hi : i < b.wire.size) :
      u (address b.output i).toNat = t (address b.output i).toNat := by
    have hit := g.wireHit hi
    exact same _ (fun record => (List.pairwise_cons.mp g.apart).1 b.wire (by simp) _ record hit)
      (fun scratch => g.wireStack _ hit (Quic.StreamFree.Registered.submem (Geometry.scratchStack _ _) scratch))
  refine ⟨h.reach,?_,fun i hi away => (wire i hi).trans (h.kept i hi away),
    fun v away => (same v away.1 away.2.2.2).trans (h.outside v away)⟩
  obtain ⟨xs,out,size,eq⟩ := h.sent
  refine ⟨xs,out,size,Eq.trans ?_ eq⟩
  unfold snapshot
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  have := payloadCount h.reach
  unfold wireSize at size
  rw [wireAddress,byteView,byteView,wire _ (by omega)]

end Quic.StreamFrame.Registered
