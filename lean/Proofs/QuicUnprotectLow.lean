import Proofs.QuicUnprotectTransfer
namespace Quic.Unprotect
open Quic.HkdfExtract (Addr)

theorem alignedPair (x y : Addr) (hx : x.toNat % 8 = 0) :
    (x ||| y) &&& 7#64 = 0#64 ↔ y.toNat % 8 = 0 := by
  have mask (z : Addr) : z &&& 7#64 = 0#64 ↔ z.toNat % 8 = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_and]
    change (z.toNat &&& (2^3-1)) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.and_or_distrib_right,(mask x).mpr hx,BitVec.zero_or,mask]

end Quic.Unprotect
