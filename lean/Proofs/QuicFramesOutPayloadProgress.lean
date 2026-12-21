import Proofs.QuicFramesOutPayloadData

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamFrame.Registered (Placed ByteWrite address_add)
open Quic.StreamRead (snapshot address)

variable {p : Profile} {b : Buffers} {q s : State} {n i : Nat}
    {orig m t u : Bytes} {slots : List (Nat × Address)}


structure Progress (b : Buffers) (q : State) (n : Nat) (orig m t : Bytes) (i : Nat) : Prop where
  room : PayloadRoom b q n
  le : i ≤ sendCount b q
  placed : Placed m t (b.atByte n) ((payloadBytes b q orig).take i)
  source : PayloadView b q orig t

theorem Progress.start (r : PayloadRoom b q n) (read : PayloadView b q orig m) :
    Progress b q n orig m m 0 :=
  ⟨r,Nat.zero_le _,Placed.nil _ _,read⟩

theorem Progress.complete (h : Progress b q n orig m t i) (done : i = sendCount b q) :
    Placed m t (b.atByte n) (payloadBytes b q orig) := by
  have := h.placed
  rw [List.take_of_length_le (by rw [h.room.length,done];omega)] at this
  exact this

theorem Progress.chunk (h : Progress b q n orig m t i) (g : Geometry p b) {d : Nat}
    (fit : i+d ≤ sendCount b q)
    (put : Placed t u (address (b.atByte n) i)
      ((List.range d).map fun j => t (address (address (sourceAt b q) i) j).toNat)) :
    Progress b q n orig m u (i+d) := by
  have r := h.room
  let xs := payloadBytes b q orig
  have size : xs.length = sendCount b q := r.length _
  have len : (xs.take i).length = i := by rw [List.length_take,size];omega
  have exactBytes : xs.take (i+d) = xs.take i ++
      ((List.range d).map fun j => t (address (address (sourceAt b q) i) j).toNat) := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_append,List.length_map,List.length_range,size];omega
    · intro j hj hj'
      rw [List.getElem_take]
      by_cases lt : j < i
      · rw [List.getElem_append_left (by omega),List.getElem_take]
      · rw [List.getElem_append_right (by omega),List.getElem_map,List.getElem_range,len,
          address_add,Nat.add_sub_of_le (by omega),h.source j (by rw [List.length_take,size] at hj;omega)]
        exact r.get orig _
  have write := h.placed.append (u := u) (ys := (List.range d).map fun j =>
      t (address (address (sourceAt b q) i) j).toNat)
    (by change Placed _ _ (address _ (xs.take i).length) _;rw [len];exact put)
    (g.atByteBound (by simp only [List.length_take,List.length_map,List.length_range,r.length]
                       have := r.fit;omega))
  rw [← exactBytes] at write
  refine ⟨r,fit,write,?_⟩
  intro j hj
  have cap : b.start + n + (xs.take (i+d)).length ≤ 1184 := by
    rw [List.length_take,size];have := r.fit;omega
  have out := g.stateWire _ (r.srcHit g hj)
  have old := g.outsideWire (by rw [List.length_take,r.length];have := r.fit;omega) h.placed _ out
  exact (g.outsideWire cap write _ out).trans (old.symm.trans (h.source j hj))

theorem Progress.byte (h : Progress b q n orig m t i) (g : Geometry p b)
    (fit : i < sendCount b q)
    (put : ByteWrite t u (address (b.atByte n) i) (t (address (sourceAt b q) i).toNat)) :
    Progress b q n orig m u (i+1) := by
  apply h.chunk g fit
  simpa [address,List.range_succ] using put.single

end Quic.FramesOut.Registered
