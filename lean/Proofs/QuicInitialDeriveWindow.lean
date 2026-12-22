import Proofs.QuicInitialDeriveAllocation
namespace Quic.InitialDerive
open Quic.HkdfExtract (Addr within atByte Stack)
variable {lo : Addr} {size : Nat} {p : Args} {a : Addr} {k : Side}

theorem Buffers.half (g : Buffers lo size p) (hit : within (atByte p.dst k.start) 48 a) :
    within p.dst 96 a := by
  rw [within,Quic.DeriveKeys.pos g.output.bound (by cases k <;> decide)] at hit
  have : k.start + 48 ≤ 96 := by cases k <;> decide
  unfold within
  omega

theorem sideBound (k : Side) : k.start ≤ 48 := by cases k <;> decide

end Quic.InitialDerive
