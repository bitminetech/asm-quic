import Proofs.QuicConnTellMoved
import Proofs.QuicConnTellArguments

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)

def socketMove (b : Buffers) (record : Address) : Move :=
  ⟨record+48,b.connection+40,false⟩

def keyMove (b : Buffers) (record : Address) : Move :=
  ⟨record+88,b.connection+2392,true⟩

def CopySpace (p : Profile) (slots : List (Nat × Address)) : Prop :=
  ∀ d ∈ slots.map Prod.fst, sharedOffset p+8 ≤ d ∨ d+8 ≤ sharedOffset p

structure RecordRoom (b : Buffers) (record : Address) (n : Nat) : Prop where
  span : inside b.list record n
  aligned : record.toNat % 8 = 0

variable {p : Profile} {b : Buffers} {m : Bytes} {n count i : Nat} {record : Address}

theorem ListReady.recordRoom (data : ListReady b m count n) (g : Geometry p b) :
    RecordRoom b (actionRecord b count) n := by
  have pos : 0 < n := by have := data.width;omega
  have eq : (actionRecord b count).toNat = b.actions.toNat + (24+count) :=
    offset_nat g.list data.enough pos
  exact ⟨inside_offset g.list data.enough pos,by
    rw [eq]
    have := g.aligned b.actions (by simp)
    have := data.aligned
    omega⟩

theorem RecordRoom.field (h : RecordRoom b record n) (g : Geometry p b) (fit : i+8 ≤ n) :
    inside b.list (record+BitVec.ofNat 64 i) 8 :=
  subinside h.span (inside_offset (subvalid g.list h.span) fit (by decide))

theorem RecordRoom.align (h : RecordRoom b record n) (g : Geometry p b) (fit : i+8 ≤ n)
    (al : i%8 = 0) : (record+BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have eq : (record+BitVec.ofNat 64 i).toNat = record.toNat+i :=
    offset_nat (subvalid g.list h.span) fit (by decide)
  rw [eq,Nat.add_mod,h.aligned,al]

theorem RecordRoom.socket (h : RecordRoom b record 216) (g : Geometry p b) :
    PayloadRoom b (socketMove b record) 32 :=
  ⟨g.connRead (d := 40) (by decide) (by decide),
    subinside h.span (inside_offset (subvalid g.list h.span) (d := 48) (by change 48+32 ≤ 216;decide) (by decide)),
    ⟨g.connAligned (d := 40) (by decide) (by decide),h.align g (i := 48) (by decide) (by decide)⟩,
    by decide⟩

theorem RecordRoom.key (h : RecordRoom b record 216) (g : Geometry p b) (size : n ≤ 128) :
    PayloadRoom b (keyMove b record) n := by
  have src := g.connRead (d := 2392) (n := 128) (by decide) (by decide)
  have dst := subinside h.span (inside_offset (subvalid g.list h.span) (d := 88)
    (w := 128) (by change 88+128 ≤ 216;decide) (by decide))
  refine ⟨?_,?_,⟨g.connAligned (d := 2392) (by decide) (by decide),
    h.align g (i := 88) (by decide) (by decide)⟩,by omega⟩
  · exact ⟨src.1,Nat.le_trans (Nat.add_le_add_left size _) src.2⟩
  · exact ⟨dst.1,Nat.le_trans (Nat.add_le_add_left size _) dst.2⟩

end Quic.ConnTell.Registered
