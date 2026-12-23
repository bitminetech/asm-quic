import Proofs.QuicUnprotectRISCV64Finish
import Expected.QuicUnprotectRISCV64Segment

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


def sampleLog (base : Address) (s : RAMMachine) : SampleTrace :=
  if (pointers s).source.toNat % 8 = 0 then
    ⟨countLog base ++ (stageLog base s ++ (alignLog base ++ fastLog base)),
      some (copyLog base s),resumeLog base s⟩
  else
    ⟨countLog base ++ (stageLog base s ++ (alignLog base ++
      (slowLog base s ++ loopLog base s 0 16))),none,[]⟩

theorem loopLogEq (h : Public s t) (i k : Nat) : loopLog base s i k = loopLog base t i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [loopLog,ih,byteLog,h.2.1]

theorem sampleLogEq (h : Public s t) : sampleLog base s = sampleLog base t := by
  simp only [sampleLog,stageLog,slowLog,copyLog,resumeLog,slot,stack,h.1,h.2.1,loopLogEq h]

theorem samplePath (e : Entry p base s perm) (r : CopyResources p base s)
    (fit : (pointers s).fits) (g : Checked p base s t) :
    ∃ u, SamplePath base t u (sampleLog base s) ∧ At p base s u 142 ∧ Sampled p s u := by
  obtain ⟨v,start,pc,hv,len⟩ := countPath e g
  obtain ⟨w,write,pos,armed⟩ := stagePath e hv pc len
  obtain ⟨a,test,h,branch⟩ := alignPath e armed pos
  unfold sampleLog
  by_cases al : (pointers s).source.toNat % 8 = 0
  · rw [if_pos al] at branch ⊢
    obtain ⟨b,invoke,call⟩ := setup e h branch
    obtain ⟨c,run,bound,ret,hc⟩ := call.run e r fit al
    obtain ⟨y,tail,rest⟩ := resume e hc ret
    exact ⟨y,⟨b,c,start.trans (write.trans (test.trans invoke)),
      by simp [countLog,stageLog,alignLog,fastLog],⟨run,bound⟩,tail,by simp [resumeLog]⟩,rest⟩
  · rw [if_neg al] at branch ⊢
    obtain ⟨b,run,done⟩ := unalignedPath e fit h branch al
    exact ⟨b,⟨b,b,start.trans (write.trans (test.trans run)),
      by simp [countLog,stageLog,alignLog,slowLog,loopLength],rfl,.done _,by simp⟩,done⟩

#print axioms samplePath
end Quic.Unprotect.RISCV64
