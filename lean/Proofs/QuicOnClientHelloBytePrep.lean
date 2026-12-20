import Proofs.QuicOnClientHelloReply
import Expected.QuicOnClientHelloByteDecoder

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordPreserved wordWritten written)
open Quic.TPWrite.Registered (ByteWrite)

variable {p : Profile} {b : Buffers} {m x y t u : Bytes} {cur ret : Address} {hi : UInt8} {n : Nat}

structure BytePrep (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address) (hi : UInt8) : Prop where
  changed : Edit p b m t (decoderOffset p) (decoderEnd p)
  cursor : wordAt t (slot p b 24) = cur
  first : t (slot p b 0).toNat = hi
  count : wordAt t (slot p b 8) = 1

theorem BytePrep.stage (g : Geometry p b)
    (cursor : x = written m (slot p b 24) cur)
    (first : ByteWrite x y (slot p b 0) hi)
    (count : t = written y (slot p b 8) 1) : BytePrep p b m t cur hi := by
  have ok := decoderFit p
  unfold decoderEnd at ok
  have e0 := Edit.word (i := decoderOffset p + 24) g (by omega) cursor
  have e1 := Edit.byte (i := decoderOffset p + 0) g (by omega) first
  have e2 := Edit.word (i := decoderOffset p + 8) g (by omega) count
  have fill : Edit p b x t (decoderOffset p) (decoderOffset p + 16) :=
    e1.thenEdit e2 (by omega) (by omega)
  refine ⟨e0.thenEdit fill (by omega) (by unfold decoderEnd;omega),?_,?_,?_⟩
  · unfold slot at cursor ⊢
    rw [fill.atWord g (by omega) (by omega)]
    rw [cursor,wordWritten]
  · unfold slot
    rw [e2.atByte g (by omega) (by omega)]
    exact (first _).trans (if_pos rfl)
  · rw [count,wordWritten]

structure ByteArgs (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address)
    (hi : UInt8) : Prop where
  changed : DecoderChange p b m t
  cursor : wordAt t (slot p b 24) = cur
  first : t (slot p b 0).toNat = hi
  count : wordAt t (slot p b 8) = 1

theorem BytePrep.args (h : BytePrep p b m t cur hi) (g : Geometry p b) :
    ByteArgs p b m t cur hi :=
  ⟨h.changed.decoder g,h.cursor,h.first,h.count⟩

theorem BytePrep.pushed (h : BytePrep p b m t cur hi) (g : Geometry p b)
    (x86 : p.stack = 8) (push : u = written t (b.fp p - 8) ret) :
    ByteArgs p b m u cur hi := by
  obtain ⟨ok,low,_⟩ := g.retSlot x86
  have saved (i : Nat) (fit : i < frame p) :
      wordAt u (cell p b i) = wordAt t (cell p b i) := by
    rw [push,wordPreserved _ _ _ _ (by rw [g.pos fit];omega)]
  have same (a : Address) (miss : ¬ (Region.mk (b.fp p - 8) 8).Contains a) :
      u a.toNat = t a.toNat := by
    unfold Region.Contains at miss
    simp only [push,written,Quic.HeapAlloc.Write.apply,miss,if_false]
  have changed : DecoderChange p b t u :=
    ⟨fun a ha => same a (fun hit => ha (Quic.StreamFree.Registered.submem ok hit)),
     fun i fit _ => saved i (by omega)⟩
  have keep (i : Nat) (fit : i ≤ 32) :
      wordAt u (slot p b i) = wordAt t (slot p b i) := by
    have := decoderFit p
    unfold decoderEnd at this
    exact saved (decoderOffset p + i) (by omega)
  have byte (i : Nat) (fit : i < 2) : u (slot p b i).toNat = t (slot p b i).toNat := by
    apply same
    simp only [Region.Contains,g.slotNat (i := i) (by omega)]
    omega
  refine ⟨(h.changed.decoder g).trans changed,?_,?_,?_⟩
  · rw [keep _ (by decide),h.cursor]
  · rw [byte _ (by decide),h.first]
  · rw [keep _ (by decide),h.count]

structure ByteReply (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address) (n : Nat) : Prop where
  changed : DecoderChange p b m t
  cursor : wordAt t (slot p b 24) = cur
  output : wordAt t (slot p b 16) = BitVec.ofNat 64 n

theorem ByteArgs.reply (h : ByteArgs p b m t cur hi) (g : Geometry p b)
    (store : u = written t (slot p b 16) (BitVec.ofNat 64 n)) : ByteReply p b m u cur n := by
  have fit := decoderFit p
  unfold decoderEnd at fit
  have edit := Edit.word (i := decoderOffset p + 16) g (by omega) store
  have change : Edit p b t u (decoderOffset p) (decoderEnd p) :=
    (Edit.refl p b t (decoderOffset p) (decoderEnd p)).thenEdit edit (by omega) (by unfold decoderEnd;omega)
  refine ⟨h.changed.trans (change.decoder g),?_,?_⟩
  · unfold slot
    rw [edit.atWord g (by omega) (by omega)]
    exact h.cursor
  · rw [store,wordWritten]

theorem byteResult {α : Type} {a : Address} {read : Address → BitVec 8}
    (size : a = 1)
    (first : read (slot p b 0) = hi.toBitVec)
    (value : Rd8.reference 1 hi = some n) (initial : α) (put : Address → α) :
    Rd8.writeReference a read (slot p b 0) initial put = put (BitVec.ofNat 64 n) := by
  rw [Rd8.writeReference,Rd8.decodeField,size,first]
  change (match Rd8.reference 1 hi with
    | none => initial
    | some v => put (BitVec.ofNat 64 v)) = _
  rw [value]

theorem Geometry.byteDecoder (g : Geometry p b) :
    Rd8.AlignedExtent (slot p b 0) 1 ∧ Rd8.AlignedExtent (slot p b 8) 8 ∧
    Rd8.AlignedExtent (slot p b 16) 8 ∧ Rd8.Apart (slot p b 16) 8 (slot p b 0) 1 ∧
    Rd8.Apart (slot p b 16) 8 (slot p b 8) 8 := by
  obtain ⟨arg,cap,out,io,co⟩ := g.decoder
  exact ⟨⟨arg.1,g.slotValid (by omega) (by decide)⟩,cap,out,fun i hi j hj => io i hi j (by omega),co⟩

end Quic.OnClientHello.Registered
