import Expected.QuicUnprotectX86Route
import Proofs.QuicUnprotectX86Finish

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



open Crypto.Baseline (Authority)
variable {auth : Authority}


variable {lft rgt : Authority}

def startLog (base : Val) (s : Cpu) : StartTrace :=
  ⟨testLog base s ++ guardLog base s,sampleLog base s,launchLog base s⟩

theorem prepareHp (e : Entry os base s) (g : Grants os base s lft) (cp : CopyCode base s)
    (fit : (pointers s).fits) :
    ∃ t, StartPath os base s t lft (startLog base s) ∧ ReadyHp base s t := by
  obtain ⟨v,pre,h⟩ := testPath e
  obtain ⟨z,branch,post⟩ := guardPath e h
  rw [if_pos fit] at post
  obtain ⟨w,stage,pc,done⟩ := samplePath e cp fit post
  obtain ⟨u,call,ready⟩ := launch e g done pc
  refine ⟨u,⟨z,w,pre.trans branch,?_,stage,call,rfl,ready.bind e g⟩,ready⟩
  change (testLog base s ++ guardLog base s).length ≤ _
  unfold guardLog
  split <;> simp only [testLog,popLog,saveLog,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] <;> decide

theorem pairedHp (e : Entry os base s) (f : Entry os base t)
    (g : Grants os base s lft) (k : Grants os base t rgt)
    (c : CopyCode base s) (d : CopyCode base t)
    (fit : (pointers s).fits) (pub : Public s t) :
    ∃ log, (∃ u, PrefixPath os base s u lft log ∧ Resumed base s u) ∧
      (∃ v, PrefixPath os base t v rgt log ∧ Resumed base t v) := by
  have same : s.regs.rcx = t.regs.rcx := congrArg Args.total pub.2.1
  have fit' : (pointers t).fits := pub.2.1 ▸ fit
  have eq : startLog base s = startLog base t := by
    simp only [startLog,launchLog,sampleLogEq pub,testLog,guardLog,spot,bottom,pub.1,same]
  obtain ⟨a,path,h⟩ := prepareHp e g c fit
  obtain ⟨b,other,j⟩ := prepareHp f k d fit'
  obtain ⟨log,⟨u,ra⟩,⟨v,rb⟩⟩ := Quic.HpCore.X86_64.equal os (childPC base)
    a b lft rgt (h.bind e g) (j.bind f k) (h.visible j pub)
  rw [eq] at path
  exact ⟨⟨startLog base t,log⟩,⟨u,⟨a,path,ra⟩,h.finish e ra⟩,
    ⟨v,⟨b,other,rb⟩,j.finish f rb⟩⟩

#print axioms pairedHp
end Quic.Unprotect.X86_64
