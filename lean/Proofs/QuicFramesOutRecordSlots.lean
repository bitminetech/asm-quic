import Proofs.QuicFramesOutRecordEffect

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers}

theorem valueNext (p : Profile) (b : Buffers) : refKind p b + 8 = refValue p b := by
  unfold refKind refValue localPtr
  rw [BitVec.add_assoc]
  cases p <;> rfl

theorem Geometry.refRange (g : Geometry p b) : inside (b.stack p) (refKind p b) 16 :=
  Quic.StreamFree.Registered.subinside (Geometry.scratchStack p b) (g.frameWord
    (off := bodyStart p + refKindOffset p) (by cases p <;> decide) (by decide))

theorem Geometry.refApart (g : Geometry p b) :
    b.record.Disjoint ⟨refKind p b,16⟩ :=
  fun x v u => g.recordStack x v (Quic.StreamFree.Registered.submem g.refRange u)

end Quic.FramesOut.Registered
