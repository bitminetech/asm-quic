import Proofs.QuicOnClientHelloSlots

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordPreserved wordWritten written)

variable {p : Profile} {b : Buffers} {m t u v : Bytes} {cur ret bound : Address} {hi lo : UInt8} {n : Nat}

/-- Includes the return slot of a nested x86 call. The ALPN scratch buffer
    is unchanged by a two-byte read. -/
structure DecoderChange (p : Profile) (b : Buffers) (m t : Bytes) : Prop where
  outside : ∀ a : Address, ¬ (b.scratch p).Contains a → t a.toNat = m a.toNat
  word : ∀ i, i + 8 ≤ frame p → i + 8 ≤ decoderOffset p ∨ decoderEnd p ≤ i →
    wordAt t (cell p b i) = wordAt m (cell p b i)

theorem DecoderChange.trans (a : DecoderChange p b m t) (c : DecoderChange p b t u) :
    DecoderChange p b m u :=
  ⟨fun v h => (c.outside v h).trans (a.outside v h),
    fun i fit sep => (c.word i fit sep).trans (a.word i fit sep)⟩

theorem Edit.decoder (h : Edit p b m t (decoderOffset p) (decoderEnd p)) (g : Geometry p b) :
    DecoderChange p b m t :=
  ⟨h.outside g (decoderFit p),fun _ fit apart => h.atWord g fit apart⟩

structure DecoderArgs (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address)
    (hi lo : UInt8) (bound : Address := b.stop) : Prop where
  changed : DecoderChange p b m t
  cursor : wordAt t (slot p b 24) = cur
  limit : p.stack = 8 → wordAt t (slot p b 32) = bound
  first : t (slot p b 0).toNat = hi
  second : t (slot p b 1).toNat = lo
  count : wordAt t (slot p b 8) = 2

theorem Prepared.args (h : Prepared p b m t cur hi lo bound) (g : Geometry p b) :
    DecoderArgs p b m t cur hi lo bound :=
  ⟨h.changed.decoder g,h.cursor,h.limit,h.first,h.second,h.count⟩

theorem Prepared.pushed (h : Prepared p b m t cur hi lo bound) (g : Geometry p b)
    (x86 : p.stack = 8) (push : u = written t (b.fp p - 8) ret) :
    DecoderArgs p b m u cur hi lo bound := by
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
  refine ⟨(h.changed.decoder g).trans changed,?_,?_,?_,?_,?_⟩
  · rw [keep _ (by decide),h.cursor]
  · intro arch
    rw [keep _ (by decide),h.limit arch]
  · rw [byte _ (by decide),h.first]
  · rw [byte _ (by decide),h.second]
  · rw [keep _ (by decide),h.count]

structure Reply (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address) (n : Nat) (bound : Address := b.stop) : Prop where
  changed : DecoderChange p b m t
  cursor : wordAt t (slot p b 24) = cur
  limit : p.stack = 8 → wordAt t (slot p b 32) = bound
  output : wordAt t (slot p b 16) = BitVec.ofNat 64 n

theorem DecoderArgs.reply (h : DecoderArgs p b m t cur hi lo bound) (g : Geometry p b)
    (store : u = written t (slot p b 16) (BitVec.ofNat 64 n)) : Reply p b m u cur n bound := by
  have fit := decoderFit p
  unfold decoderEnd at fit
  have edit := Edit.word (i := decoderOffset p + 16) g (by omega) store
  have change : Edit p b t u (decoderOffset p) (decoderEnd p) :=
    (Edit.refl p b t (decoderOffset p) (decoderEnd p)).thenEdit edit (by omega) (by unfold decoderEnd;omega)
  refine ⟨h.changed.trans (change.decoder g),?_,?_,?_⟩
  · unfold slot
    rw [edit.atWord g (by omega) (by omega)]
    exact h.cursor
  · intro arch
    unfold slot
    rw [edit.atWord g (by omega) (by omega)]
    exact h.limit arch
  · rw [store,wordWritten]

theorem fieldResult {α : Type} {a : Address} {read : Address → BitVec 8}
    (size : a = 2)
    (first : read (slot p b 0) = hi.toBitVec)
    (second : read (slot p b 1) = lo.toBitVec)
    (value : Rd16.reference 2 hi lo = some n) (initial : α) (put : Address → α) :
    Rd16.writeReference a read (slot p b 0) initial put = put (BitVec.ofNat 64 n) := by
  have next : slot p b 0 + 1 = slot p b 1 := slot_address p b 1
  rw [Rd16.writeReference,Rd16.decodeField,size,first,next,second]
  change (match Rd16.reference 2 hi lo with
    | none => initial
    | some v => put (BitVec.ofNat 64 v)) = _
  rw [value]

end Quic.OnClientHello.Registered
