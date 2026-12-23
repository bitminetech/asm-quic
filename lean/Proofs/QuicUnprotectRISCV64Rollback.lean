import Proofs.QuicUnprotectRISCV64Fail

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

def rejectLog (base : Address) (s : RAMMachine) :=
  testLog base s ++ (guardLog base s ++ restoreLog base (stack s))

theorem rollback (e : Entry p base s perm) (bad : ¬(pointers s).fits) :
    ∃ out, Path base s (rejectLog base s) out ∧ Returned p s out 3 := by
  obtain ⟨v,pre,h⟩ := testPath e
  obtain ⟨z,branch,post⟩ := guardPath e h
  rw [if_neg bad] at post
  obtain ⟨out,ret,done⟩ := failure e bad post
  exact ⟨out,pre.trans (branch.trans ret),done⟩

theorem pairedRollback {other : Native.Rights} (e : Entry p base s perm) (f : Entry p base t other)
    (bad : ¬(pointers s).fits) (pub : Public s t) :
    ∃ log : List Event, log.length ≤ 39 ∧
      (∃ out, Path base s log out ∧ Returned p s out 3) ∧
      (∃ out, Path base t log out ∧ Returned p t out 3) := by
  have same : total s = total t := congrArg Args.total pub.2.1
  have failed : ¬(pointers t).fits := pub.2.1 ▸ bad
  have eq : rejectLog base s = rejectLog base t := by
    simp only [rejectLog,testLog,guardLog,stack,pub.1,same]
  refine ⟨rejectLog base s,?_,rollback e bad,?_⟩
  · unfold rejectLog guardLog
    split <;> simp only [testLog,restoreLog,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] <;> decide
  · rw [eq]
    exact rollback f failed

#print axioms pairedRollback
end Quic.Unprotect.RISCV64
