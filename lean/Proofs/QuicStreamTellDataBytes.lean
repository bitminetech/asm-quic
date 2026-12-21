import Proofs.QuicStreamTellDataMemory

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid submem written)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

set_option maxHeartbeats 2000000

variable {b : Buffers} {p : Profile} {m : Bytes} {q : Request} {x : Segment}
    {count n : Nat}

theorem ListReady.payloadBytes (data : ListReady b m count (dataBytes n)) (g : Geometry p b)
    (span : BlockSpan b x) (content : SegmentAt (localBytes b m) x)
    (pos : 0 < n) (fits : n ≤ x.data.length) (q : Request) :
    byteRun (dataMemory b m q count n x) ((actionRecord b count).toNat+32) (x.data.take n) := by
  intro i hi
  rw [List.getElem_take]
  rw [List.length_take,Nat.min_eq_left fits] at hi
  have dst := data.dataDst g x pos
  have src := span.dataSrc g count (by omega)
  have room := data.transferRoom g span pos fits
  have reach := offset_in g.state room.src hi
  have keep := (data.headerFrame g q).state g _ reach
  have addr : ((dataMove b count x).src + BitVec.ofNat 64 i).toNat =
      (dataMove b count x).src.toNat+i :=
    offset_nat (subvalid g.state room.src) (w := 1) hi (by decide)
  rw [addr] at keep
  unfold dataMemory copiedBytes
  rw [← dst,if_pos (by omega),Nat.add_sub_cancel_left,keep,src,Nat.add_assoc]
  exact content.payload i (by omega)

theorem ListReady.padding (data : ListReady b m count (dataBytes n)) (g : Geometry p b)
    (q : Request) (x : Segment) (pos : 0 < n) :
    byteRun (dataMemory b m q count n x) ((actionRecord b count).toNat+32+n)
      (List.replicate ((n+7)/8*8-n) 0) := by
  intro i hi
  rw [List.getElem_replicate]
  rw [List.length_replicate] at hi
  have fit := dataFit n
  have top : n+i < (n+7)/8*8 := by unfold dataBytes at fit;omega
  have pos16 : (actionRecord b count+16).toNat = (actionRecord b count).toNat+16 :=
    data.atField g (d := 16) (by omega)
  have pos24 : (actionRecord b count+24).toNat = (actionRecord b count).toNat+24 :=
    data.atField g (d := 24) (by omega)
  have dst := data.dataDst g x pos
  unfold dataMemory copiedBytes
  rw [if_neg (by omega)]
  have skip (t : Bytes) (v w : Address) (lo : v.toNat+8 ≤ (actionRecord b count).toNat+32) :
      written t v w ((actionRecord b count).toNat+32+n+i) = t ((actionRecord b count).toNat+32+n+i) :=
    if_neg (by dsimp only;omega)
  rw [dataHeader,skip _ _ _ (by omega),skip _ _ _ (by omega),data.position g]
  have enough := data.enough
  unfold dataBytes at enough
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,postedNat g (by omega)]
  simp only [Action.stateByte,actionCommit,Action.actionByte,Action.actionHeader,dataBytes]
  rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

theorem ListReady.dataRecord (data : ListReady b m count (dataBytes n)) (g : Geometry p b)
    (span : BlockSpan b x) (content : SegmentAt (localBytes b m) x)
    (pos : 0 < n) (fits : n ≤ x.data.length) (q : Request) :
    byteRun (dataMemory b m q count n x) (actionRecord b count).toNat
      (Notice.encode q.stream (.data (x.data.take n))) := by
  have a := data.prefix g q x pos
  have b' := data.payloadBytes g span content pos fits q
  have pad := data.padding g q x pos
  rw [Notice.encode,Notice.body,Notice.kind,Notice.size,List.length_take,Nat.min_eq_left fits,
    ← List.append_assoc,← List.append_assoc]
  apply byteRun.append
  · apply a.append
    rw [dataPrefixLength];exact b'
  · change byteRun _ (_ + (dataPrefix q n ++ x.data.take n).length) _
    rw [List.length_append,dataPrefixLength,List.length_take,Nat.min_eq_left fits,← Nat.add_assoc]
    exact pad

end Quic.StreamTell.Registered
