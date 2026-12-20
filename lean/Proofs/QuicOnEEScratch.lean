import Proofs.QuicOnEEScratchCopy

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten)
open Quic.TPWrite.Registered (ByteWrite)
open Quic.TPRead (Wire)

variable {p : Profile} {b : Buffers} {m t : Bytes} {i : Nat} {x : UInt8}

structure LocalChange (p : Profile) (b : Buffers) (m t : Bytes) : Prop where
  kept : Unpublished p b m t
  word : ∀ d, d+8 ≤ frame p → d+8 ≤ decoderOffset p ∨ decoderEnd p ≤ d →
    wordAt t (cell p b d) = wordAt m (cell p b d)

theorem DecoderChange.localChange (h : DecoderChange p b m t) : LocalChange p b m t :=
  ⟨h.kept,h.word⟩

theorem stageLength (g : Geometry p b) (store : t = written m (slot p b 0) 9) :
    LocalChange p b m t ∧ wordAt t (slot p b 0) = 9 := by
  have fit := decoderFit p
  unfold decoderEnd at fit
  have change := Edit.word (i := decoderOffset p+0) g (by omega) store
  have edit : Edit p b m t (decoderOffset p) (decoderEnd p) :=
    (Edit.refl p b m (decoderOffset p) (decoderEnd p)).thenEdit change (by omega)
      (by unfold decoderEnd;omega)
  exact ⟨(edit.decoder g).localChange,by rw [store,wordWritten]⟩

theorem stepScratch (g : Geometry p b) (hi : i < 9)
    (store : ByteWrite m t (plus b.tls i) x) (count : wordAt m (slot p b 0) = 9) :
    LocalChange p b m t ∧ wordAt t (slot p b 0) = 9 := by
  obtain ⟨keep,_,words⟩ := tls_change g hi store
  have fit := decoderFit p
  unfold decoderEnd at fit
  exact ⟨⟨keep,fun d bound _ => words d bound⟩,
    (words (decoderOffset p+0) (by omega)).trans count⟩

theorem remainingPositive (hi : i < 9) : BitVec.ofNat 64 (9-i) ≠ 0 := by
  have test : ∀ j : Fin 9, BitVec.ofNat 64 (9-j.val) ≠ 0 := by decide
  exact test ⟨i,hi⟩

theorem countStep (hi : i < 9) : BitVec.ofNat 64 (9-i) - 1 = BitVec.ofNat 64 (9-(i+1)) := by
  have eq : 9-i = 9-(i+1)+1 := by omega
  rw [eq,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end Quic.OnEE.Registered
