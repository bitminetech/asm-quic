import Proofs.QuicStreamOutRetries
import Proofs.QuicStreamOutCharge

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

variable {p : Profile} {b : Buffers} {q : State} {w : Word} {x : Address} {n : Nat}
    {orig : Bytes} {ans : StreamFrame.Result}

def lossJob (q : State) : Transfer :=
  let r := q.losses.slot 0
  ⟨r.first,r.stop-r.first,false⟩

def ValidLoss (b : Buffers) (q : State) :=
  q.losses.Valid b.q.queue.base b.q.sent.toNat

theorem ValidLoss.head (valid : ValidLoss b q) (pending : q.losses.count ≠ 0) :
    (q.losses.slot 0).first < (q.losses.slot 0).stop ∧
    (q.losses.slot 0).stop ≤ b.q.sent.toNat :=
  (valid.2.1 0 (Nat.pos_of_ne_zero pending)).2

theorem ValidLoss.bound (valid : ValidLoss b q) (pending : q.losses.count ≠ 0) :
    (lossJob q).count ≤ b.q.sent.toNat ∧ (lossJob q).count < 2^64 := by
  have := (valid.head pending).2
  have := b.q.sent.toBitVec.isLt
  change b.q.sent.toNat < 2^64 at this
  simp only [lossJob]
  omega

theorem LossImage.head (h : LossImage b w q.losses) :
    (w (b.stream+136)).toNat = (q.losses.slot 0).first ∧
    (w (b.stream+144)).toNat = (q.losses.slot 0).stop := by
  have last := h.stop 0 (by decide)
  rw [rangeEnd] at last
  exact ⟨h.first 0 (by decide),last⟩

theorem maskedCount (h : (x.setWidth 8).toNat = n) : x &&& 255 = 0 ↔ n = 0 := by
  rw [← h,← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_setWidth]
  change x.toNat &&& (2^8-1) = 0 ↔ x.toNat % 2^8 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem successfulRetry (within : Within b.q q) (eq : frameResult b orig q (lossJob q) = ans)
    (ok : reply ans = .sent) : 0 < ans.report.1 ∧ ans.report.1 ≤ (lossJob q).count := by
  refine ⟨?_,sentCount within eq ok⟩
  cases ans with
  | sent plan xs =>
    have attempt := attemptFrame b orig q (lossJob q)
    rw [eq] at attempt
    have good := written within attempt
    rcases good.active with pos | fin
    · exact pos
    · have bad : false = true := (good.last.mp fin).1
      contradiction
  | _ => contradiction

end Quic.StreamOut.Registered
