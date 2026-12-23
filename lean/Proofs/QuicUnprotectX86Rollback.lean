import Proofs.QuicUnprotectX86Fail

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


def rejectLog (base : Val) (s : Cpu) :=
  testLog base s ++ (guardLog base s ++ popLog base s.regs.rsp)

theorem rollback (e : Entry os base s) (bad : ¬(pointers s).fits) :
    ∃ out, Path base s (rejectLog base s) out ∧ Returned s out 3 := by
  obtain ⟨v,pre,h⟩ := testPath e
  obtain ⟨z,branch,post⟩ := guardPath e h
  rw [if_neg bad] at post
  obtain ⟨out,ret,done⟩ := failure e bad post
  exact ⟨out,pre.trans (branch.trans ret),done⟩

theorem pairedRollback (e : Entry os base s) (f : Entry os base t)
    (bad : ¬(pointers s).fits) (pub : Public s t) :
    ∃ log : List Event, log.length ≤ 26 ∧
      (∃ out, Path base s log out ∧ Returned s out 3) ∧
      (∃ out, Path base t log out ∧ Returned t out 3) := by
  have same : s.regs.rcx = t.regs.rcx := congrArg Args.total pub.2.1
  have failed : ¬(pointers t).fits := pub.2.1 ▸ bad
  have eq : rejectLog base s = rejectLog base t := by
    simp only [rejectLog,testLog,guardLog,spot,bottom,pub.1,same]
  refine ⟨rejectLog base s,?_,rollback e bad,?_⟩
  · unfold rejectLog guardLog
    split <;> simp only [testLog,popLog,saveLog,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] <;> decide
  · rw [eq]
    exact rollback f failed

#print axioms pairedRollback
end Quic.Unprotect.X86_64
