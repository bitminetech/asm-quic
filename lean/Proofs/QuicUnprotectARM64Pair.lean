import Expected.QuicUnprotectARM64Route
import Proofs.QuicUnprotectARM64Finish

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


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope}


variable {lft rgt : BorrowScope}

def startLog (base : Address) (s : State) : StartTrace :=
  ⟨testLog base s ++ guardLog base s,sampleLog base s,launchLog base⟩

theorem prepareHp (e : Entry os base s) (g : Grants os base s lft) (cp : CopyCode base s)
    (fit : (pointers s).fits) :
    ∃ t, StartPath os base s t lft (startLog base s) ∧ Ready base s t := by
  obtain ⟨v,pre,h⟩ := testPath e
  obtain ⟨z,branch,post⟩ := guardPath e h
  rw [if_pos fit] at post
  obtain ⟨w,stage,pc,done⟩ := samplePath e cp fit post
  obtain ⟨u,call,ready⟩ := launch e done pc
  refine ⟨u,⟨z,w,pre.trans branch,?_,stage,call,rfl,ready.bind e g⟩,ready⟩
  change (testLog base s ++ guardLog base s).length ≤ _
  unfold guardLog
  split <;> simp only [testLog,prefixLog,restoreLog,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] <;> decide

theorem pairedHp (e : Entry os base s) (f : Entry os base t)
    (g : Grants os base s lft) (k : Grants os base t rgt)
    (c : CopyCode base s) (d : CopyCode base t)
    (fit : (pointers s).fits) (pub : Public s t) :
    ∃ log, (∃ u, PrefixPath os base s u lft log ∧ Resumed base s u) ∧
      (∃ v, PrefixPath os base t v rgt log ∧ Resumed base t v) := by
  have same : reg s 3 = reg t 3 := congrArg Args.total pub.2.1
  have fit' : (pointers t).fits := pub.2.1 ▸ fit
  have eq : startLog base s = startLog base t := by
    simp only [startLog,launchLog,sampleLogEq pub,testLog,guardLog,stack,pub.1,same]
  obtain ⟨a,path,h⟩ := prepareHp e g c fit
  obtain ⟨b,other,j⟩ := prepareHp f k d fit'
  obtain ⟨log,runA,runB⟩ := Quic.HpCore.ARM64.preserving os (childPC base)
    a b lft rgt (h.bind e g) (j.bind f k) (h.visible j pub)
  obtain ⟨u,ra,ha⟩ := h.finish e runA
  obtain ⟨v,rb,hb⟩ := j.finish f runB
  rw [eq] at path
  exact ⟨⟨startLog base t,log⟩,⟨u,⟨a,path,ra⟩,ha⟩,
    ⟨v,⟨b,other,rb⟩,hb⟩⟩

#print axioms pairedHp
end Quic.Unprotect.ARM64
