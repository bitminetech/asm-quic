import Proofs.QuicTPWriteAppendByte

namespace Quic.TPWrite.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {m m₀ t u : Bytes} {x : Input}

structure Recorded (p : Profile) (b : Buffers) (m m₀ t : Bytes) (x : Input) : Prop where
  result : outcome b m₀ t x
  stable : Stable p b t m₀
  keeps : Keeps p b m t

theorem lengthDiff (b : Buffers) (n : Nat) :
    dest b n - b.answer - 8 = BitVec.ofNat 64 n := by
  unfold dest
  rw [BitVec.add_comm (b.answer + 8),BitVec.add_comm b.answer,← BitVec.add_assoc,BitVec.add_sub_cancel,
    BitVec.add_sub_cancel]

theorem answerAccess (p : Profile) (b : Buffers) : writes p b b.answer 8 :=
  .inl (by simp [inside,Buffers.output])

theorem Appended.record (g : Geometry p b) (valid : Valid x)
    (h : Appended p b m t 0 (reference x valid)) (init : Stable p b m m₀)
    (packetInit : SamePacket b m₀ m)
    (store : u = written t b.answer (BitVec.ofNat 64 (reference x valid).length)) :
    Recorded p b m m₀ u x := by
  subst u
  have wire : packet b m₀ t 0 (reference x valid) := by
    refine ⟨h.changed.1,fun j hj => ?_⟩
    rw [h.changed.2 j hj,packetInit j hj]
  refine ⟨wire.answer g valid rfl,?_,h.keeps.trans (StackSame.keeps ?_ g)⟩
  · intro v hv
    exact (if_neg (show ¬ (b.answer.toNat ≤ v.toNat ∧ v.toNat < b.answer.toNat+8)
      from hv.1)).trans (init.compose h.stable v hv)
  · intro v hv
    exact if_neg (show ¬ (b.answer.toNat ≤ v.toNat ∧ v.toNat < b.answer.toNat+8)
      from fun hit => g.outputApart (r := b.stack p) (by simp) v hit hv)

end Quic.TPWrite.Registered
