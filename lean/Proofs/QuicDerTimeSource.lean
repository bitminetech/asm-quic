import Proofs.QuicDerTimePieces

namespace Quic.DerTime.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (wordAt)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {n i j : Nat}

theorem View.read (h : View b m orig) (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 24) :
    wordAt m (b.tlv + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE orig (b.tlv.toNat + d) 8) := by
  have off : (b.tlv + BitVec.ofNat 64 d).toNat = b.tlv.toNat + d :=
    offset_nat g.event (d := d) (w := 8) fit (by decide)
  rw [wordAt,off]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  have room : d+i+1 ≤ b.input.size := by change d+i+1 ≤ 24; omega
  have v : b.input.Contains (b.input.base + BitVec.ofNat 64 (d+i)) := by
    unfold Region.Contains
    rw [offset_nat g.event room (by decide)]
    omega
  have z := h _ (.inl v)
  rw [offset_nat g.event room (by decide),← Nat.add_assoc] at z
  exact z

theorem View.header (h : View b m orig) (g : Geometry p b) (src : Source b orig x) :
    wordAt m b.tlv = BitVec.ofNat 64 x.tag.toNat ∧
    wordAt m (b.tlv+8) = BitVec.ofNat 64 b.start ∧
    wordAt m (b.tlv+16) = BitVec.ofNat 64 (b.start + x.content.length) := by
  have tag := h.read g (d := 0) (by decide)
  have first := h.read g (d := 8) (by decide)
  have last := h.read g (d := 16) (by decide)
  change wordAt m (b.tlv+0#64) = BitVec.ofNat 64 (readLE orig b.tlv.toNat 8) at tag
  rw [BitVec.add_zero,src.tag] at tag
  rw [src.first] at first
  rw [src.last] at last
  exact ⟨tag,first,last⟩

theorem Source.atByte (src : Source b orig x) (g : Geometry p b) (h : View b m orig)
    (hi : i < x.content.length) :
    m (b.cursor + BitVec.ofNat 64 i).toNat = x.content[i] := by
  have fit : b.start + i + 1 ≤ b.window.size := by
    change _ ≤ b.extent
    have := src.fits
    omega
  have eq : b.cursor + BitVec.ofNat 64 i = b.window.base + BitVec.ofNat 64 (b.start+i) := by
    rw [Buffers.cursor,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [eq,h _ (.inr (by
    have := offset_nat g.window fit (by decide)
    unfold Region.Contains
    rw [this]
    omega)),offset_nat g.window fit (by decide)]
  rw [←Nat.add_assoc]
  exact src.bytes i hi

theorem Source.atField (src : Source b orig x) (g : Geometry p b) (h : View b m orig)
    (sh : Shape x n) (hi : i < 6) (hj : j < count n i) :
    m (position b n i + BitVec.ofNat 64 j).toNat =
      (piece x n i)[j]'(by rw [sh.length hi]; exact hj) := by
  rw [position,BitVec.add_assoc,← BitVec.ofNat_add,src.atByte g h (by have := sh.room hi; omega)]
  simp only [piece,List.getElem_take,List.getElem_drop]

theorem Source.fieldInside (src : Source b orig x) (g : Geometry p b)
    (sh : Shape x n) (hi : i < 6) {w : Nat} (small : j+w ≤ count n i) (pos : 0 < w) :
    inside b.window (position b n i + BitVec.ofNat 64 j) w := by
  rw [position,Buffers.cursor,BitVec.add_assoc,BitVec.add_assoc,←BitVec.ofNat_add,←BitVec.ofNat_add]
  refine inside_offset g.window ?_ pos
  change _ ≤ b.extent
  have := src.fits
  have := sh.room hi
  omega

theorem Source.lastInside (src : Source b orig x) (g : Geometry p b)
    (pos : 0 < x.content.length) :
    inside b.window (b.cursor + BitVec.ofNat 64 (x.content.length-1)) 1 := by
  rw [Buffers.cursor,BitVec.add_assoc,←BitVec.ofNat_add]
  refine inside_offset g.window ?_ (by decide)
  change _ ≤ b.extent
  have := src.fits
  omega

theorem Source.lastByte (src : Source b orig x) (g : Geometry p b) (h : View b m orig)
    (pos : 0 < x.content.length) :
    x.content.getLast? = some (m (b.cursor + BitVec.ofNat 64 (x.content.length-1)).toNat) := by
  rw [src.atByte g h (by omega),List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]

end Quic.DerTime.Registered
