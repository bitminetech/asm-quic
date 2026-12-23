import Expected.QuicUnprotectRISCV64Route
import Proofs.QuicUnprotectRISCV64Resumed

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





variable {lft rgt : Native.Rights}

def startLog (base : Address) (s : RAMMachine) : StartTrace :=
  ⟨testLog base s ++ guardLog base s,sampleLog base s,launchLog base⟩

theorem prepareHp (e : Entry p base s lft) (g : Grants p base s lft) (cp : CopyResources p base s)
    (fit : (pointers s).fits) :
    ∃ t, StartPath p base s t lft (startLog base s) ∧ Ready p base s t := by
  obtain ⟨v,pre,h⟩ := testPath e
  obtain ⟨z,branch,post⟩ := guardPath e h
  rw [if_pos fit] at post
  obtain ⟨w,stage,pos,done⟩ := samplePath e cp fit post
  obtain ⟨u,call,ready⟩ := launch e done pos
  refine ⟨u,⟨z,w,pre.trans branch,?_,stage,call,rfl,ready.bind e g⟩,ready⟩
  change (testLog base s ++ guardLog base s).length ≤ _
  unfold guardLog
  split <;> simp only [testLog,restoreLog,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range] <;> decide

theorem pairedHp (e : Entry p base s lft) (f : Entry p base t rgt)
    (g : Grants p base s lft) (k : Grants p base t rgt)
    (c : CopyResources p base s) (d : CopyResources p base t)
    (fit : (pointers s).fits) (pub : Public s t) :
    ∃ log, (∃ u, PrefixPath p base s u lft log ∧ Resumed p base s u) ∧
      (∃ v, PrefixPath p base t v rgt log ∧ Resumed p base t v) := by
  have same : total s = total t := congrArg Args.total pub.2.1
  have fit' : (pointers t).fits := pub.2.1 ▸ fit
  have eq : startLog base s = startLog base t := by
    simp only [startLog,launchLog,sampleLogEq pub,testLog,guardLog,stack,pub.1,same]
  obtain ⟨a,path,h⟩ := prepareHp e g c fit
  obtain ⟨b,other,j⟩ := prepareHp f k d fit'
  obtain ⟨log,⟨u,ra⟩,⟨v,rb⟩⟩ := Quic.HpCore.RISCV64.equal p (childPC base)
    a b lft rgt (h.bind e g) (j.bind f k) (h.visible j pub)
  rw [eq] at path
  exact ⟨⟨startLog base t,log⟩,⟨u,⟨a,path,ra⟩,h.finish e ra⟩,
    ⟨v,⟨b,other,rb⟩,j.finish f rb⟩⟩

#print axioms pairedHp
end Quic.Unprotect.RISCV64
