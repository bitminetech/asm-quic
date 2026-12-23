import Expected.QuicUnprotectMemory

namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader Span)

variable {lo : Addr} {n : Nat} {p : Args} {m t : Reader}

theorem rejected (h : Buffers lo n p) (bad : ¬p.fits)
    (same : ∀ a, ¬within lo n a → t a = m a) : Post lo n p m t 3 := by
  have unchanged : p.expected m = (3,p.packet m) := by
    unfold Args.expected result
    unfold Args.fits at bad
    rw [if_neg bad]
  refine ⟨by rw [unchanged];rfl,?_,fun a off _ => same a off,fun _ => same⟩
  intro i hi
  rw [unchanged]
  change UInt8.ofBitVec (t (atByte p.buf i)) = UInt8.ofBitVec (m (atByte p.buf i))
  apply congrArg UInt8.ofBitVec
  apply same
  apply h.packet.2
  have endAt := h.packet.1
  unfold within atByte
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

end Quic.Unprotect
