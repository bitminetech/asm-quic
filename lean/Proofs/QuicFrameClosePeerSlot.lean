import Proofs.QuicFrameCloseDecoderResult

namespace Quic.FrameClose.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def indexOfError (b : Buffers) : Nat := if b.app then 1 else 0

theorem peerSlot (b : Buffers) (p : Profile) :
    b.peer p = (b.args p).slot (indexOfError b) := by
  unfold Buffers.peer indexOfError
  cases b.app <;> rfl

theorem peerCell {b : Buffers} {p : Profile} (g : Geometry p b) :
    Cell p b (b.peer p) := by
  rw [peerSlot]
  exact resultWord g (by unfold indexOfError; split <;> decide)

theorem peerFloor {b : Buffers} {p : Profile} (g : Geometry p b) :
    (b.fp p).toNat ≤ (b.peer p).toNat := by
  have h := g.output.2.1
  have lim := (resultWord g (j := 0) (by decide)).fit
  change (b.output p + BitVec.ofNat 64 0).toNat + 8 ≤ 2^64 at lim
  rw [BitVec.add_zero] at lim
  have le := g.fp_nat
  have size := g.below
  have hi : outputAt p + 16 ≤ frame p := by cases p <;> decide
  unfold writable at size
  unfold Buffers.peer
  cases b.app <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.toNat_add,
    show (8 : Address).toNat = 8 by rfl,show (0 : Address).toNat = 0 by rfl] <;> omega

end Quic.FrameClose.Registered
