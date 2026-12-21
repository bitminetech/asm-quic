import Expected.QuicStreamTellReceiveChanges
import Proofs.QuicStreamTellRemaining

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

variable {initial : Bytes} {start : Nat} {top : StreamFree.Shape}

theorem ReceiveChanges.result {l : StreamFree.Layout} {extent : Nat} {out : State} {more : Bool}
    (e : ReceiveChanges l extent q m s t out more) :
    receive q s s.queue = if more then finalSize q out else out := by
  induction e with
  | empty queue => rw [queue,receive];rfl
  | gap queue diff => rw [queue,receive,if_pos diff];rfl
  | short queue pos small => rw [queue,receive,if_neg (fun ne => ne pos),if_pos small];rfl
  | split queue pos enough size lt _ =>
    subst_vars
    unfold deliveredSize at lt
    rw [queue,receive,if_neg (fun ne => ne pos),if_neg (Nat.not_lt.mpr enough)]
    dsimp only
    rw [if_pos lt];rfl
  | release queue pos enough size full _ _ _ _ _ ih =>
    subst_vars
    unfold deliveredSize at full
    rw [queue,receive,if_neg (fun ne => ne pos),if_neg (Nat.not_lt.mpr enough)]
    dsimp only
    rw [if_neg (Nat.not_lt.mpr (Nat.le_of_eq full.symm))]
    exact ih

theorem Matches.putWord {d : Nat} {v : Address} (same : Matches b.extent (localBytes b m) u)
    (addr : v.toNat = b.arena.toNat+d) (w : Address) :
    Matches b.extent (localBytes b (written m v w)) (put u d w) := by
  intro i hi
  simp only [localBytes,written,put,HeapAlloc.Write.apply,addr,Nat.add_le_add_iff_left,Nat.add_assoc,
    Nat.add_lt_add_iff_left,Nat.add_sub_add_left]
  split
  · rfl
  · exact same i hi

theorem LoopReady.consume (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (enough : 40 ≤ room q s) (positive : 0 < x.data.length) :
    Matches b.extent (localBytes b (counted b m q s x))
      (Registered.consume b.layout (localBytes b m) s (selectedSize q s x)) := by
  have ready := ok.list.source.dataReady ok.list.aligned enough x.data.length
  have em := ready.dataFrame g q x (selectedBounds enough positive).1
  have same : Matches b.extent (localBytes b (dataMemory b m q s.count (selectedSize q s x) x))
      (localBytes b m) := em.localView g
  dsimp only [counted,counters,Registered.consume]
  exact (same.putWord (g.streamAddr (d := 312) (by decide)) _).putWord
    (g.connAddr (d := 2144) (by decide)) _

theorem LoopReady.dropHead (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (enough : 40 ≤ room q s) (positive : 0 < x.data.length) (xs : List Segment) :
    Matches b.extent (localBytes b (detached b m q s x xs))
      (Registered.dropHead b.layout (localBytes b m) s xs (selectedSize q s x)) :=
  (ok.consume g enough positive).putWord (g.streamAddr (d := 304) (by decide)) _

theorem LoopReady.keepSuffix (ok : LoopReady b initial m start q s tx top) (g : Geometry p b)
    (enough : 40 ≤ room q s) (positive : 0 < x.data.length) (hit : x ∈ s.queue)
    (lt : selectedSize q s x < x.data.length) :
    Matches b.extent (localBytes b (remainder b m q s x))
      (Registered.keepSuffix b.layout (localBytes b m) s x (selectedSize q s x)) := by
  have span := ok.front.span _ hit
  have end' := span.fits
  obtain ⟨dst,src⟩ := span.payloadPosition g lt
  obtain ⟨a,c⟩ := span.addresses g
  have step := ((ok.consume g enough positive).putWord c
    (BitVec.ofNat 64 (x.data.length-selectedSize q s x))).putWord a
      (BitVec.ofNat 64 x.offset+BitVec.ofNat 64 (selectedSize q s x))
  rw [← BitVec.ofNat_add] at step
  intro i hi
  dsimp only [remainder,retained,copiedBytes,Registered.keepSuffix,localBytes]
  rw [dst,src]
  by_cases inside : x.block+24 ≤ i ∧ i < x.block+24+(x.data.length-selectedSize q s x)
  · rw [if_pos (by omega),if_pos inside]
    have pos : b.arena.toNat+(x.block+24)+selectedSize q s x+
        (b.arena.toNat+i-(b.arena.toNat+(x.block+24))) = b.arena.toNat+(i+selectedSize q s x) := by omega
    rw [pos,trimmed,← BitVec.ofNat_add]
    exact step _ (by omega)
  · rw [if_neg (by omega),if_neg inside,trimmed,← BitVec.ofNat_add]
    exact step i hi

end Quic.StreamTell.Registered
