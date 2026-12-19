import Proofs.QuicTPReadTokenStore

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def tokenMask (p : Profile) (b : Buffers) (cur : Address) : Address :=
  (tokenBase p b ||| cur) &&& 7

theorem tokenAligned {p : Profile} {b : Buffers} {cur : Address}
    (aligned : tokenMask p b cur = 0) : cur.toNat % 8 = 0 := by
  rw [tokenMask,BitVec.and_or_distrib_right] at aligned
  have low := congrArg BitVec.toNat (BitVec.or_eq_zero_iff.mp aligned).2
  rw [BitVec.toNat_and] at low
  change cur.toNat &&& (2^3-1) = 0 at low
  rw [Nat.and_two_pow_sub_one_eq_mod] at low
  exact low

end Quic.TPRead.Registered
