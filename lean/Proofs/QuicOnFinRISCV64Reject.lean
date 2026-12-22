import Proofs.QuicOnFinRISCV64Test
import Expected.QuicOnFinRISCV64Exit

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


theorem finish (e : Entry p base s perm) (h : Written p base s t)
    (same : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt) :
    ∃ out, Path base t (restoreLog base (stack s)) out ∧ Exit p base s out := by
  obtain ⟨v,last,pc,sp,saved,result,mem,frame⟩ := restorePath e h
  refine ⟨v,last,pc,sp,saved,result,frame,?_⟩
  have eq : (view p v).byteAt = (view p t).byteAt := by
    funext a
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    exact congrArg (fun m => m[(p.physical a).toNat]?) mem
  rw [eq]
  exact same

def rejectLog (base : Address) (s : RAMMachine) :=
  testLog base s ++ [quiet base 156] ++ restoreLog base (stack s)

theorem reject (e : Entry p base s perm) (bad : Quic.OnFin.length (pointers base s) ≠ 32) :
    ∃ out, Path base s (rejectLog base s) out ∧ Exit p base s out := by
  obtain ⟨t,path,h⟩ := test e
  rw [if_neg bad] at h
  obtain ⟨step,pos⟩ := h.pos.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 306 site156
  have back : Written p base s (set t (offset base 160) 10 306) := by
    refine ⟨pos,h.sp.keep (by decide),?_,h.slots⟩
    rw [badLength _ _ _ bad]
    exact written pos (by decide)
  obtain ⟨out,tail,exit⟩ := finish e back h.data
  exact ⟨out,(path.trans step).trans tail,exit⟩

end Quic.OnFin.RISCV64
