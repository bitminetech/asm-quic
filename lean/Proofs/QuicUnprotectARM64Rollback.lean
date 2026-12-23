import Proofs.QuicUnprotectARM64Fail

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}

def rejectLog (base : Address) (s : State) :=
  testLog base s ++ (guardLog base s ++ restoreLog base (stack s))

theorem rollback (e : Entry os base s) (bad : ¬(pointers s).fits) :
    ∃ out, Path (win os) base s (rejectLog base s) out ∧ Returned s out 3 := by
  obtain ⟨v,pre,h⟩ := testPath e
  obtain ⟨z,branch,post⟩ := guardPath e h
  rw [if_neg bad] at post
  obtain ⟨out,ret,done⟩ := failure e bad post
  exact ⟨out,pre.trans (branch.trans ret),done⟩

theorem pairedRollback (e : Entry os base s) (f : Entry os base t)
    (bad : ¬(pointers s).fits) (pub : Public s t) :
    ∃ log : List Event, log.length ≤ 24 ∧
      (∃ out, Path (win os) base s log out ∧ Returned s out 3) ∧
      (∃ out, Path (win os) base t log out ∧ Returned t out 3) := by
  have same : reg s 3 = reg t 3 := congrArg Args.total pub.2.1
  have failed : ¬(pointers t).fits := pub.2.1 ▸ bad
  have eq : rejectLog base s = rejectLog base t := by
    simp only [rejectLog,testLog,guardLog,stack,pub.1,same]
  refine ⟨rejectLog base s,?_,rollback e bad,?_⟩
  · unfold rejectLog guardLog
    split <;> simp only [testLog,prefixLog,restoreLog,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] <;> decide
  · rw [eq]
    exact rollback f failed

#print axioms pairedRollback
end Quic.Unprotect.ARM64
