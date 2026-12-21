import Proofs.QuicConnTellLookupData

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


open Quic.StreamFree (word front)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)

def VisitSpace (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d ∈ slots.map Prod.fst, sharedOffset p+48 ≤ d ∨ d+8 ≤ sharedOffset p+16

def streamWord (b : Buffers) (i : Nat) := word (b.layout.slot i)
def streamPtr (b : Buffers) (i : Nat) := b.arena + streamWord b i
def successor (xs : List Stream) := word (front (xs.map Stream.index))

theorem Walking.first (src : Walking b m q c [] xs tx) (g : Geometry p b)
    (bank : Installed p b m t slots) : wordAt t (b.connection+2184) = successor xs :=
  (bank.connField g (d := 2184) (by decide)).trans (congrArg word src.pending.links.front_eq)

theorem Walking.live (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b) :
    word x.index ≠ -1 :=
  ((src.arena g).index_word src.pending.next.1).2

structure SlotData (b : Buffers) (m : Bytes) (i : Nat) (xs : List Stream) : Prop where
  read : inside b.state (streamPtr b i+24) 8
  aligned : (streamPtr b i+24).toNat % 8 = 0
  link : wordAt m (streamPtr b i+24) = successor xs

theorem Walking.slot (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (bank : Installed p b m t slots) : SlotData b t x.index xs := by
  obtain ⟨ok,link⟩ := src.pending.next
  obtain ⟨_,hi,al⟩ : fixedBytes ≤ b.layout.slot x.index ∧
      b.layout.slot x.index+352 ≤ src.heap.start ∧ b.layout.slot x.index%8 = 0 :=
    src.pending.bounds.slot_fit ok
  have := src.heap.containsHeap
  have fit : b.layout.slot x.index+24+8 ≤ b.extent := by omega
  have addr : streamPtr b x.index+24 = b.arena + word (b.layout.slot x.index+24) := by
    rw [streamPtr,streamWord,word,word,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have pos : (streamPtr b x.index+24).toNat = b.arena.toNat+(b.layout.slot x.index+24) := by
    rw [addr]
    exact offset_nat g.state fit (by decide)
  have hit : inside b.state (streamPtr b x.index+24) 8 := by
    rw [addr];exact inside_offset g.state fit (by decide)
  refine ⟨hit,by rw [pos];have := g.aligned b.arena (by simp);omega,?_⟩
  rw [sameWord g.state hit (bank.state g),successor,← link]
  simp only [wordAt,pos,readLE,localBytes,Nat.add_assoc,word]

theorem reserveFit (p : Profile) : sharedOffset p+32+8 ≤ frame p := by cases p <;> decide

def visitSlots (p : Profile) (b : Buffers) (m : Bytes) (i : Nat) (slots : List (Nat × Address)) :=
  (sharedOffset p+32,wordAt m b.reserve)::(sharedOffset p+16,word b.layout.conn)::
    (sharedOffset p+24,streamWord b i)::slots

theorem Walking.stage (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (bank : Installed p b m t (visitSlots p b m x.index slots)) : Staged p b t q c x := by
  have st := src.installed g bank
  have off (i : Nat) (fit : sharedOffset p+i+8 ≤ Registered.frame p) (w : Address)
      (mem : (sharedOffset p+i,w) ∈ visitSlots p b m x.index slots) :
      readLE t ((b.fp p).toNat + (sharedOffset p+i)) 8 = w.toNat := by
    have val := congrArg BitVec.toNat (bank.value _ _ mem)
    rw [wordAt,g.cellNat fit,value64] at val
    exact val
  refine ⟨st.request,st.cursor,st.capacity,st.offset,?_,?_,?_⟩ <;>
    rw [scratchAt,g.cellNat (inputFit p)]
  · rw [off 16 (inputFit _) (word b.layout.conn) (by simp [visitSlots])]
    have := g.conn
    have := g.tableBound
    have := g.extent
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_assoc,show sharedOffset p+16+8 = sharedOffset p+24 by omega,
      off 24 (outputFit _) (streamWord b x.index) (by simp [visitSlots])]
    exact (src.arena g).slot_word src.pending.next.1
  · rw [Nat.add_assoc,show sharedOffset p+16+16 = sharedOffset p+32 by omega,
      off 32 (reserveFit _) (wordAt m b.reserve) (by simp [visitSlots]),wordAt,value64]
    exact (reserveEq g (fun _ => bank.input g (by simp))).symm

end Quic.ConnTell.Registered
