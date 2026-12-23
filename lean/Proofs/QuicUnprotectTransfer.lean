import Proofs.QuicUnprotectLayout
import Proofs.QuicCopyReference

namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader Span)
variable {p : Args} {lo a : Addr} {n k : Nat} {m t u : Reader}

theorem Buffers.dst (h : Buffers lo n p) : Span lo n p.hp.sample 16 :=
  (h.child (Nat.le_refl n)).sample

theorem Buffers.touch (h : Buffers lo n p) (hi : k ≤ 16) (hit : within p.hp.sample k a) :
    writable p a :=
  .inr (by unfold within at *;omega)

theorem Buffers.separate (h : Buffers lo n p) (fit : p.fits) :
    Quic.Copy.Separated p.hp.sample p.source 16 := by
  intro x hit src
  rw [p.sourceAt] at src
  have lim : p.pn.toNat + 4 + 16 ≤ p.total.toNat := by unfold Args.fits at fit;omega
  exact h.packetFree x (subrange h.packet.bound lim src)
    (h.inWork (by change within _ 16 x at hit;unfold within at *;omega))

theorem Buffers.transfer (h : Buffers lo n p) (fit : p.fits)
    (same : ∀ a, ¬within lo n a → t a = m a)
    (out : Quic.Copy.Copied t u p.hp.sample p.source 16) : Copied lo n p m u := by
  constructor
  · intro i hi
    rw [out,if_pos (show Quic.Copy.Inside p.hp.sample 16 _ from inside h.dst.bound hi)]
    have diff : (atByte p.hp.sample i).toNat - p.hp.sample.toNat = i := by
      rw [index h.dst.bound hi];omega
    rw [diff]
    exact same _ ((h.source fit).away hi)
  · intro a off free
    rw [out,if_neg (show ¬Quic.Copy.Inside _ _ _ from free),same a off]

end Quic.Unprotect
