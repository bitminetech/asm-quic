import Proofs.QuicFramesOutAckExtent
import Proofs.QuicFramesOutExtend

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


open Quic.StreamFrame.Registered (Placed)
variable {r : Address} {xs : List UInt8}

theorem ackPacketKept (g : Geometry p b)
    (packet : AckFrame.Registered.packet (ackBuffers p b r) t u b.start xs)
    (v : Address) (hit : b.wire.Contains v)
    (away : v.toNat < (b.atByte 0).toNat ∨ (b.atByte 0).toNat + xs.length ≤ v.toNat) :
    u v.toNat = t v.toNat := by
  change b.output.toNat ≤ v.toNat ∧ v.toNat < b.output.toNat+1184 at hit
  rw [g.atByteNat (by have := g.start;omega)] at away
  let i := v.toNat - b.output.toNat
  have loc : b.output.toNat+i = v.toNat := Nat.add_sub_of_le hit.1
  have eq := packet.2 i (by omega)
  change u (b.output.toNat+i) = if i < b.start then t (b.output.toNat+i)
    else xs[i-b.start]?.getD (t (b.output.toNat+i)) at eq
  rw [loc] at eq
  rw [eq]
  split
  · rfl
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem ackPacketData (g : Geometry p b)
    (packet : AckFrame.Registered.packet (ackBuffers p b r) t u b.start xs)
    (i : Nat) (hi : i < xs.length) :
    u (address (b.atByte 0) i).toNat = xs[i] := by
  have := packet.1
  rw [atByte_add,Nat.zero_add,g.atByteNat (by omega)]
  have eq := packet.2 (b.start+i) (by omega)
  change u (b.output.toNat+(b.start+i)) = if b.start+i < b.start then _
    else xs[b.start+i-b.start]?.getD _ at eq
  rw [eq,if_neg (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]
  rfl

def ackFree (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d ∈ slots.map Prod.fst, d+8 ≤ sharedOffset p ∨ sharedOffset p+32 ≤ d

theorem Installed.afterAck (bank : Installed p b m t (ackSlots p b slots)) (g : Geometry p b)
    (free : ackFree p slots)
    (packet : AckFrame.Registered.packet (ackBuffers p b r) t u b.start xs)
    (preserve : ∀ v : Address, AckFrame.Registered.untouched p (ackBuffers p b r) v →
      u v.toNat = t v.toNat) :
    ∃ m', Placed m m' (b.atByte 0) xs ∧ Installed p b m' u slots := by
  classical
  let next : Bytes := fun i =>
    if (b.scratch p).Contains (BitVec.ofNat 64 i) then m i else u i
  have eq (v : Address) :
      next v.toNat = if (b.scratch p).Contains v then m v.toNat else u v.toNat := by
    simp only [next,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have old (d : Nat) (w : Address) (mem : (d,w) ∈ slots) : (d,w) ∈ ackSlots p b slots :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  refine ⟨next,⟨?_,?_⟩,?_,?_,fun d w mem => bank.aligned d w (old d w mem)⟩
  · intro i hi
    rw [eq,if_neg]
    · exact ackPacketData g packet i hi
    rw [atByte_add]
    have := packet.1
    exact fun hit => g.wireStack _ (g.atByteHit (by omega))
      (submem (Geometry.scratchStack _ _) hit)
  · intro v hv
    rw [eq]
    split
    · rfl
    next out =>
      refine Eq.trans ?_ (bank.outside v out)
      by_cases wire : b.wire.Contains v
      · exact ackPacketKept g packet v wire hv
      exact preserve v ⟨fun hit => out (submem g.ackOut hit),wire,
        fun hit => out (submem (g.ackScratch r) hit)⟩
  · intro v out
    rw [eq,if_neg out]
  · intro d w mem
    obtain ⟨fit,loc,_⟩ := bank.aligned d w (old d w mem)
    have valid : (Region.mk (cell p b d) 8).Valid := subvalid g.scratch fit
    refine (sameWord valid ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans (bank.value d w (old d w mem))
    intro v hit
    have live := submem fit hit
    refine preserve v ⟨?_,fun wire => g.wireStack v wire
      (submem (Geometry.scratchStack _ _) live),?_⟩
    · intro h
      change (scratchAt p b 24).toNat ≤ v.toNat ∧ v.toNat < (scratchAt p b 24).toNat+8 at h
      rw [g.sharedNat (by decide)] at h
      have := free d (List.mem_map.mpr ⟨(d,w),mem,rfl⟩)
      simp only [Region.Contains] at hit
      omega
    · intro h
      have last := h.2
      have bound := g.ackStackEnd r
      change v.toNat < ((ackBuffers p b r).stack p).base.toNat + AckFrame.Registered.writable p at last
      change _ + (AckFrame.Registered.writable p + p.stack) = _ at bound
      have : (cell p b d).toNat ≤ v.toNat := hit.1
      omega

end Quic.FramesOut.Registered
