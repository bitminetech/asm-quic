import Proofs.QuicSendVNRISCV64Spill
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem Site.copyDest (q : Site i) (base : Address) :
    offset base (i+14+2) + (delta i).signExtend 64 = offset base copyOff := by
  rw [offset,BitVec.add_assoc]
  apply congrArg (base + ·)
  rcases q with rfl|rfl|rfl <;> decide +kernel

theorem copyEven (e : Entry p base s perm) : (offset base copyOff).toNat % 2 = 0 := by
  have := e.aligned
  have lo := e.before
  have eq : offset base copyOff = base - 46176 := by
    rw [BitVec.sub_eq_add_neg];rfl
  rw [eq,BitVec.toNat_sub];simp;omega

end Quic.SendVN.RISCV64
