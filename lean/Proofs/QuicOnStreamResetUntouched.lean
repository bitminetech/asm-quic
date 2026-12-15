import Proofs.QuicOnStreamResetBounds
import Proofs.QuicLookupBorrow

namespace Quic.OnStreamReset.Loans
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte disp mutableAt)
variable {p : Profile} {c : Data p} (h : Loans c)
include h

theorem untouched {i j k : Nat} (out : c.d.b.output = atByte c.base k)
    (short : k ≤ 16) (pos : i+j < ownSize p) (apart : i+8 ≤ k ∨ k+8 ≤ i) (hj : j < 8) :
    ¬ mutableAt p c.d.b (atByte (atByte c.base i) j) := by
  have ht := h.stack
  simp only [Data.stack] at ht
  have hb := h.baseNat
  have sz : 32 ≤ ownSize p := by cases p <;> decide
  have ho := congrArg BitVec.toNat out
  rw [disp (by omega)] at ho
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  change ¬ mutableAt p c.d.b (atByte c.base (i+j))
  simp only [mutableAt,Region.Contains,Lookup.Buffers.result,Lookup.Buffers.frame]
  rw [disp (by omega)]
  simp only [Lookup.Buffers.stack] at hb
  omega

end Quic.OnStreamReset.Loans
