import Proofs.QuicKeyUpdateRISCV64Fields
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.ExpandLabel (collect collect_split)
open Quic.NextRxKeys.RISCV64 (wordEq)

theorem hpEq (p : Placement) (t u : RAMMachine) (a b : Address)
    (first : mappedBytes (view p t) a 8 = mappedBytes (view p u) b 8)
    (last : mappedBytes (view p t) (offset a 8) 8 = mappedBytes (view p u) (offset b 8) 8) :
    collect (view p t).byteAt a 16 = collect (view p u).byteAt b 16 := by
  rw [collect_split _ a 8 8,collect_split _ b 8 8,wordEq first]
  exact congrArg (_ ++ ·) (wordEq last)

theorem nextAddress (r : Resident p base s t) :
    Quic.NextRxKeys.RISCV64.pointers (nextPC base) t = nextArgs (pointers base s) := by
  have c : Quic.NextRxKeys.RISCV64.conn t = conn s := r.connEq
  simp only [Quic.NextRxKeys.RISCV64.pointers,c,Quic.NextRxKeys.RISCV64.tmp,
    Quic.NextRxKeys.RISCV64.stack,r.spEq,Quic.NextRxKeys.RISCV64.childPC,nextPC,nextArgs,pointers,childPC,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Quic.KeyUpdate.RISCV64
