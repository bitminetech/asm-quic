import Proofs.QuicFramesOutPayloadRoom

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamFrame.Registered (Placed address_add)
open Quic.StreamRead (snapshot address)

variable {p : Profile} {b : Buffers} {q s : State} {n i : Nat}
    {orig m t u : Bytes} {slots : List (Nat × Address)}

def payloadBytes (b : Buffers) (q : State) (orig : Bytes) :=
  ((readRequest b orig).crypto.drop q.sent.toNat).take (sendCount b q)

def PayloadView (b : Buffers) (q : State) (orig t : Bytes) :=
  ∀ i < sendCount b q, t (address (sourceAt b q) i).toNat = orig (address (sourceAt b q) i).toNat

theorem PayloadRoom.length (r : PayloadRoom b q n) (orig : Bytes) :
    (payloadBytes b q orig).length = sendCount b q := by
  simp only [payloadBytes,readRequest,request,snapshot,List.length_take,List.length_drop,
    List.length_map,List.length_range]
  have := r.range
  omega

theorem PayloadRoom.get (r : PayloadRoom b q n) (orig : Bytes)
    (hi : i < (payloadBytes b q orig).length) :
    (payloadBytes b q orig)[i] = orig (address (sourceAt b q) i).toNat := by
  simp only [payloadBytes,readRequest,request,snapshot,List.getElem_take,List.getElem_drop,
    List.getElem_map,List.getElem_range,sourceAddr,address_add]
  rfl

theorem DataView.stableArena (h : DataView p b orig m s) (g : Geometry p b)
    (bank : Installed p b m t slots) (inState : b.state.Contains (address b.arena i))
    (unchanged : stable b i) : t (address b.arena i).toNat = orig (address b.arena i).toNat := by
  have away := (List.pairwise_cons.mp g.apart).1
  exact (bank.state g inState).trans (h.keep _ ⟨unchanged,away _ (by simp) _ inState,
    away _ (by simp) _ inState,away _ (by simp) _ inState,
    fun live => away _ (by simp) _ inState (submem (Geometry.scratchStack p b) live)⟩)

theorem PayloadRoom.view (r : PayloadRoom b q n) (g : Geometry p b)
    {word : Word} {headers loans : Nat → Prop} (owned : Loans b word headers loans)
    (bank : Installed p b m t slots) (h : DataView p b orig m s) : PayloadView b q orig t := by
  intro i hi
  have hit := r.srcHit g hi
  have base : b.source = address b.arena b.cryptoOffset := rfl
  rw [sourceAddr,address_add,base,address_add] at hit ⊢
  have := r.range
  exact h.stableArena g bank hit (owned.crypto _ (by omega))

def Moved (b : Buffers) (q : State) (n : Nat) (t u : Bytes) :=
  ∀ v : Address, u v.toNat =
    if Copy.Inside (b.atByte n) (sendCount b q) v then
      t (address (sourceAt b q) (v.toNat - (b.atByte n).toNat)).toNat else t v.toNat

theorem moved {before after : Copy.ByteMemory}
    (old : ∀ v : Address, t v.toNat = UInt8.ofBitVec (before v))
    (now : ∀ v : Address, u v.toNat = UInt8.ofBitVec (after v))
    (ok : Copy.Copied before after (b.atByte n) (sourceAt b q) (sendCount b q)) :
    Moved b q n t u := by
  intro v
  rw [now,ok]
  split <;> exact (old _).symm

theorem Moved.placed (run : Moved b q n t u) (r : PayloadRoom b q n)
    (g : Geometry p b) (source : PayloadView b q orig t) :
    Placed t u (b.atByte n) (payloadBytes b q orig) := by
  constructor
  · intro i hi
    have hit : i < sendCount b q := (r.length orig) ▸ hi
    have loc := r.dstNat g hit
    have within : Copy.Inside (b.atByte n) (sendCount b q) (address (b.atByte n) i) := by
      unfold Copy.Inside;omega
    rw [run,if_pos within,loc,Nat.add_sub_cancel_left,r.get orig hi]
    exact source i hit
  · intro v away
    rw [r.length] at away
    rw [run,if_neg (by unfold Copy.Inside;omega)]

end Quic.FramesOut.Registered
