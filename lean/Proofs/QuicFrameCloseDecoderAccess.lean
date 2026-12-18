import Proofs.QuicFrameCloseDecoderLink
import Proofs.QuicStreamFreeView
import Proofs.QuicFrameCloseReference

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside wordAt)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamLost.Linked (Incoming)
open Quic.Lookup (atByte Holds Loan)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat} {m orig : Bytes}

theorem decoderSlot (g : Geometry p b) (h : V3.CanWrite (b.args p) v n) :
    n = 8 ∧ Cell p b v ∧ inside (b.args p).result v 8 := by
  obtain ⟨rfl,j,hj,rfl⟩ := h
  have h := inside_offset (subvalid g.scratch (outputInside g)) (d := 8*j) (w := 8)
    (by change 8*j + 8 ≤ 32; omega) (by decide)
  have wr := subinside (outputInside g) h
  refine ⟨rfl,⟨Geometry.inStack wr,wr,subvalid g.scratch wr,?_⟩,h⟩
  have addr := offset_nat (subvalid g.scratch (outputInside g)) (d := 8*j) (w := 8)
    (by change 8*j + 8 ≤ 32; omega) (by decide)
  change (b.output p + BitVec.ofNat 64 (8*j)).toNat % 8 = 0
  simp only at addr
  rw [addr]
  have := g.output.2.2
  omega

theorem decoderAccess (g : Geometry p b) (h : V3.CanRead p (b.args p) v n) :
    (n = 1 ∧ b.wire.Contains v) ∨
    (n = 8 ∧ v.toNat % 8 = 0 ∧ inside b.input v 8) ∨
    (p.stack = 8 ∧ n = 8 ∧ inside (b.stack p) v 8) := by
  rcases h with ⟨rfl,h|h|⟨k,h⟩⟩|⟨rfl,i,_,hi,h⟩
  · subst v
    exact .inr (.inl ⟨rfl,g.requestAlign,by simp [V3.Args.bounds,Buffers.args,inside,Buffers.input]⟩)
  · subst v
    have off := offset_nat g.event (d := 8) (w := 8) (by change 8+8 ≤ 24; decide) (by decide)
    simp only [Buffers.input] at off
    refine .inr (.inl ⟨rfl,?_,inside_offset g.event (d := 8) (by change 8 + 8 ≤ 24; decide) (by decide)⟩)
    change (b.request + BitVec.ofNat 64 8).toNat % 8 = 0
    rw [off]
    have := g.requestAlign
    omega
  · subst v
    exact .inr (.inr ⟨k,rfl,k ▸ Geometry.inStack g.nested⟩)
  · subst v
    have fit := inside_offset g.packetValid (d := i) (w := 1) hi (by decide)
    exact .inl ⟨rfl,submem fit (by change (Region.mk ((b.args p).byte i) 1).Contains _; simp [Region.Contains])⟩

theorem viewWord (g : Geometry p b) (h : View b m orig)
    (r : inside b.input v 8) : wordAt m v = word orig v := by
  unfold wordAt word
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have x := h _ (.inl (offset_in g.event r hi))
  have pos := offset_nat (subvalid g.event r) (d := i) (w := 1) hi (by decide)
  exact pos ▸ x

theorem decoderWords (g : Geometry p b) (h : View b m orig) (a : Agrees b orig) :
    wordAt m b.request = BitVec.ofNat 64 b.first ∧
    wordAt m (b.request+8) = BitVec.ofNat 64 b.stop := by
  exact ⟨(viewWord g h (by simp [inside,Buffers.input])).trans a.first,
    (viewWord g h (inside_offset g.event (d := 8) (by change 8 + 8 ≤ 24; decide) (by decide))).trans a.stop⟩

theorem decoderText (g : Geometry p b) {read prior : Address → BitVec 8}
    (stable : Immutable p b read prior)
    (h : readsImage prior b.decoder (V3.Linked.text p)) :
    Holds read b.decoder (V3.Linked.text p) := by
  intro i hi
  have mem : b.decoderCode p ∈ b.images p := by simp [Buffers.images]
  have valid := g.executable mem
  have addr := offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [stable _ ⟨_,mem,?_⟩]
  · exact h i hi
  · unfold Region.Contains atByte
    simp only [Buffers.decoderCode] at addr ⊢
    rw [addr]
    change _ ∧ _ < _ + (V3.Linked.text p).length
    omega

end Quic.FrameClose.Registered
