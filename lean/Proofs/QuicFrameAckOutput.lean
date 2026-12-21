import Proofs.QuicFrameAckChange

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)

variable {p : Profile} {b : Buffers} {m t : Bytes} {next err : Address}
    {xs : Slots}

def cursor (first : Nat) : Outcome → Address
  | .truncated => 0
  | .frameEncoding n | .protocolViolation n | .ack n _ => BitVec.ofNat 64 (first+n)

def errorCode : Outcome → Address
  | .truncated | .frameEncoding _ => 7
  | .protocolViolation _ => 10
  | .ack _ _ => 0

def finishBytes (b : Buffers) (m : Bytes) (next err : Address) :=
  written (written m b.result next) (b.result+8) err

theorem Geometry.outputPair (g : Geometry p b) : inside b.output b.result 16 :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem Geometry.outputLow (g : Geometry p b) : inside b.output b.result 8 := by
  simp [inside,Buffers.output]

theorem Geometry.outputHigh (g : Geometry p b) : inside b.output (b.result+8) 8 :=
  inside_offset g.output (d := 8) (by change 8+8 ≤ 16;decide) (by decide)

theorem Geometry.outputPos (g : Geometry p b) : (b.result+8).toNat = b.result.toNat+8 :=
  offset_nat g.output (d := 8) (w := 8) (by change 8+8 ≤ 16;decide) (by decide)

theorem Geometry.outputWrite (g : Geometry p b) : writes p b b.result 8 :=
  .inr (.inr (.inl g.outputLow))

theorem Geometry.outputWriteHigh (g : Geometry p b) : writes p b (b.result+8) 8 :=
  .inr (.inr (.inl g.outputHigh))

theorem finishOutside (g : Geometry p b) (out : t = finishBytes b m next err) :
    UnchangedExcept b.output m t := by
  intro v hv
  have lone : (Region.mk v 1).Contains v := by simp [Region.Contains]
  have sep : (Region.mk v 1).Disjoint b.output := by
    intro x hx hy
    have eq : x = v := BitVec.eq_of_toNat_eq (by simp only [Region.Contains] at hx; omega)
    exact hv (eq ▸ hy)
  exact (writeElsewhere g.outputHigh sep out v lone).trans
    (writeElsewhere g.outputLow sep (w := next) rfl v lone)

theorem finishResult (g : Geometry p b) (out : t = finishBytes b m next err) :
    wordAt t b.result = next ∧ wordAt t (b.result+8) = err := by
  rw [out,finishBytes,wordWritten,
    wordPreserved _ _ _ _ (.inr (Nat.le_of_eq g.outputPos.symm)),wordWritten]
  exact ⟨rfl,rfl⟩

theorem finishSaved (h : Saved p b m xs) (g : Geometry p b)
    (fit : ∀ i x, (i,x) ∈ xs → i + 8 ≤ frame p)
    (out : t = finishBytes b m next err) : Saved p b t xs := by
  apply h.keep fit g
  intro v hv
  exact finishOutside g out v ((List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1
    _ (by simp) v (submem (Geometry.scratchStack p b) hv))

theorem finishState (g : Geometry p b) (out : t = finishBytes b m next err)
    (v : Address) (hit : b.state.Contains v) : t v.toNat = m v.toNat :=
  finishOutside g out v ((List.pairwise_cons.mp g.apart).1 _ (by simp) v hit)

theorem finishWorkspace (g : Geometry p b) (out : t = finishBytes b m next err)
    (v : Address) (hit : b.workspace.Contains v) : t v.toNat = m v.toNat :=
  finishOutside g out v ((List.pairwise_cons.mp
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _ (by simp) v hit)

end Quic.FrameAck.Registered
