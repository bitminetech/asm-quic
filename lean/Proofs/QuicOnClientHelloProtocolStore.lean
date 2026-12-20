import Proofs.QuicOnClientHelloScratch
import Proofs.QuicOnClientHelloProtocol

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem)
open Quic.TPRead (Wire)

variable {p : Profile} {b : Buffers} {m t : Bytes} {ret value : Address}

theorem protocolPush (g : Geometry p b) (x86 : p.stack = 8)
    (push : t = written m (b.fp p - 8) ret)
    {payload : Wire} (len : payload.length ≤ 4080) (copied : Copied b m payload payload.length) (count : wordAt m (slot p b 0) = BitVec.ofNat 64 payload.length) :
    DecoderChange p b m t ∧ Copied b t payload payload.length ∧ wordAt t (slot p b 0) = BitVec.ofNat 64 payload.length := by
  obtain ⟨ok,low,_⟩ := g.retSlot x86
  have saved (i : Nat) (fit : i < frame p) :
      wordAt t (cell p b i) = wordAt m (cell p b i) := by
    rw [push,wordPreserved _ _ _ _ (by rw [g.pos fit];omega)]
  have outside (a : Address) (h : ¬ (b.scratch p).Contains a) : t a.toNat = m a.toNat := by
    have miss : ¬ (Region.mk (b.fp p - 8) 8).Contains a := fun hit => h (submem ok hit)
    unfold Region.Contains at miss
    simp only [push,written,Quic.HeapAlloc.Write.apply,miss,if_false]
  have := decoderFit p
  unfold decoderEnd at this
  refine ⟨⟨outside,fun i fit _ => saved i (by omega)⟩,?_,(saved (decoderOffset p + 0) (by omega)).trans count⟩
  intro i hi live
  rw [outside _ (fun hit => g.workApart _ (submem (Geometry.scratchStack _ _) hit) (g.stage_byte (Nat.lt_of_lt_of_le hi len)).2.1)]
  exact copied i hi live

theorem protocolStore (g : Geometry p b) (store : t = written m (slot p b 8) value) :
    DecoderChange p b m t ∧ wordAt t (slot p b 8) = value := by
  have fit := decoderFit p
  unfold decoderEnd at fit
  have change := Edit.word (i := decoderOffset p+8) g (by omega) store
  have edit : Edit p b m t (decoderOffset p) (decoderEnd p) :=
    (Edit.refl p b m (decoderOffset p) (decoderEnd p)).thenEdit change (by omega)
      (by unfold decoderEnd;omega)
  exact ⟨edit.decoder g,by rw [store,wordWritten]⟩

end Quic.OnClientHello.Registered
