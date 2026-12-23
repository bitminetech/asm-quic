import Expected.QuicUnprotectARM64Entry

namespace Quic.Unprotect.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64

def Returned (s out : State) (status : Address) :=
  out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
  (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
  reg out 0 = status ∧ Post (bottom s) 1728 (pointers s) s.mem.read8 out.mem.read8 status

end Quic.Unprotect.ARM64
