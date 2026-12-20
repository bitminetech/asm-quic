import Proofs.QuicOnClientHelloEdit

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written)
open Quic.TPWrite.Registered (ByteWrite)

variable {p : Profile} {b : Buffers} {m t u x y z : Bytes} {cur : Address} {hi lo : UInt8}

structure Stashed (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address) (bound : Address := b.stop) : Prop where
  changed : Edit p b m t (decoderOffset p + 24) (decoderEnd p)
  cursor : wordAt t (slot p b 24) = cur
  limit : p.stack = 8 → wordAt t (slot p b 32) = bound

theorem Stashed.single (g : Geometry p b) (noRet : p.stack = 0)
    (store : t = written m (slot p b 24) cur) : Stashed p b m t cur := by
  have ok := decoderFit p
  unfold decoderEnd at ok
  have edit := Edit.word (i := decoderOffset p + 24) g (by omega) store
  refine ⟨?_,?_,by omega⟩
  · simpa [decoderEnd,noRet] using edit
  · rw [store,wordWritten]

variable {bound : Address}

theorem Stashed.pair (g : Geometry p b) (hasRet : p.stack = 8)
    (save : x = written m (slot p b 24) cur)
    (stop : t = written x (slot p b 32) bound) : Stashed p b m t cur bound := by
  have ok := decoderFit p
  unfold decoderEnd at ok
  have e1 := Edit.word (i := decoderOffset p + 24) g (by omega) save
  have e2 := Edit.word (i := decoderOffset p + 32) g (by omega) stop
  refine ⟨e1.thenEdit e2 (by omega) (by unfold decoderEnd;omega),?_,?_⟩
  · unfold slot
    rw [e2.atWord g (by omega) (by omega),save]
    exact wordWritten _ _ _
  · intro _
    rw [stop,wordWritten]

theorem Geometry.slotInside (g : Geometry p b) {i n : Nat}
    (fit : i + n ≤ 32 + p.stack) (pos : 0 < n) :
    Quic.HeapFree.Registered.inside (b.scratch p) (slot p b i) n := by
  have ok := decoderFit p
  unfold decoderEnd at ok
  exact g.frameWord (off := decoderOffset p + i) (by omega) pos

theorem Stashed.copyFirst (h : Stashed p b m t cur bound) (g : Geometry p b)
    (first : ByteWrite t x (slot p b 0) hi) :
    Edit p b m x (decoderOffset p) (decoderEnd p) := by
  have ok := decoderFit p
  unfold decoderEnd at ok
  have e1 := Edit.byte (i := decoderOffset p + 0) g (by omega) first
  exact h.changed.thenEdit e1 (by omega) (by unfold decoderEnd;omega)

theorem Stashed.prepare (h : Stashed p b m t cur bound) (g : Geometry p b)
    (first : ByteWrite t x (slot p b 0) hi) (second : ByteWrite x y (slot p b 1) lo)
    (count : z = written y (slot p b 8) 2) : Prepared p b m z cur hi lo bound := by
  have ok := decoderFit p
  unfold decoderEnd at ok
  have e1 := Edit.byte (i := decoderOffset p + 0) g (by omega) first
  have e2 := Edit.byte (i := decoderOffset p + 1) g (by omega) second
  have e3 := Edit.word (i := decoderOffset p + 8) g (by omega) count
  have pair : Edit p b t y (decoderOffset p) (decoderOffset p + 2) :=
    e1.thenEdit e2 (by omega) (by omega)
  have all : Edit p b t z (decoderOffset p) (decoderOffset p + 16) :=
    pair.thenEdit e3 (by omega) (by omega)
  refine ⟨h.changed.thenEdit all (by omega) (by unfold decoderEnd;omega),?_,?_,?_,?_,?_⟩
  · unfold slot
    rw [all.atWord g (by omega) (by omega)]
    exact h.cursor
  · intro stack
    unfold slot
    rw [all.atWord g (by omega) (by omega)]
    exact h.limit stack
  · unfold slot
    rw [e3.atByte g (by omega) (by omega),e2.atByte g (by omega) (by omega)]
    exact (first _).trans (if_pos rfl)
  · unfold slot
    rw [e3.atByte g (by omega) (by omega)]
    exact (second _).trans (if_pos rfl)
  · rw [count,wordWritten]

end Quic.OnClientHello.Registered
