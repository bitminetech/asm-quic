import Proofs.QuicAppFramesRecordEffect

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)

def Recorded.payload (c : Recorded) (b : Buffers) : Address :=
  if c.control = .retire then b.q.sequence.toBitVec else 0

theorem Recorded.words (c : Recorded) (b : Buffers) :
    AddRef.FrameRef.mk (c.control.kind.extractLsb' 0 8) (c.control.kind.extractLsb' 8 8)
      (c.control.kind.extractLsb' 16 16) (c.control.kind.extractLsb' 32 32)
      (c.payload b) = c.control.record b.q := by cases c <;> rfl

variable {p : Profile} {b : Buffers}

theorem valueNext (p : Profile) (b : Buffers) : refKind p b + 8 = refValue p b := by
  unfold refKind refValue localPtr
  rw [BitVec.add_assoc]
  cases p <;> rfl

theorem Geometry.refRange (g : Geometry p b) : inside (b.stack p) (refKind p b) 16 :=
  g.localInside (off := 32) (by decide) (by decide)

theorem Geometry.refApart (g : Geometry p b) :
    b.record.Disjoint ⟨refKind p b,16⟩ :=
  fun x v u => g.recordStack x v (Quic.StreamFree.Registered.submem g.refRange u)

end Quic.AppFrames.Registered
