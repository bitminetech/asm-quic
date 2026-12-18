import Proofs.QuicOnStreamFrameX86Call
import Proofs.QuicOnStreamFrameArithmetic

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem addCarry (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.add .q a b f) = decide (2^64 ≤ a.toNat + b.toNat) := by
  have uval (x : Address) : Value.uval .q x = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp only [Cc.eval, Flags.add, Flags.addCF, uval, Size.bits]

theorem shifted (a : Address) (f : Flags) (x y z : Bool) :
    Cc.ne.eval (Flags.shiftFlags .shr .q a (a >>> 62) 62 x y z f) =
      decide (a >>> 62 ≠ 0#64) := by
  unfold Cc.eval Flags.shiftFlags
  have mask (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask,BEq.beq]

end Quic.OnStreamFrame.X86_64
