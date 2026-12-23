import Proofs.QuicUnprotectTransfer
namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte)

theorem Buffers.maskTouch {p : Args} {lo a : Addr} {n : Nat}
    (h : Buffers lo n p) (hit : within p.hp.mask 16 a) : writable p a := by
  right
  rw [within,h.maskAt] at hit
  rw [within,h.sampleAt]
  omega

end Quic.Unprotect
