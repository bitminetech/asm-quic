import Expected.QuicUnprotectRISCV64Return
import Proofs.QuicUnprotectFail
import Proofs.QuicUnprotectRISCV64Guard

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem failure (e : Entry p base s perm) (bad : ¬(pointers s).fits) (h : Reject p base s t) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧ Returned p s out 3 := by
  obtain ⟨out,run,pc,sp,nv,rv,mem,frame⟩ := restorePath e h.1
  refine ⟨out,run,pc,sp,nv,frame,rv,?_⟩
  apply rejected e.buffers bad
  intro a away
  refine Eq.trans ?_ (h.2 a (fun hit => away (narrow e hit)))
  change (out.mem.get? _).getD 0 = (t.mem.get? _).getD 0
  rw [mem]

#print axioms failure
end Quic.Unprotect.RISCV64
