import Proofs.QuicUnprotectX86Invoke
import Proofs.QuicUnprotectX86Rep
import Expected.QuicUnprotectX86Segment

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



def sampleLog (base : Val) (s : Cpu) : SampleTrace :=
  if (pointers s).source.toNat % 8 = 0 then
    ⟨alignLog base s ++ setupLog base s,some (copyLog base s),resumeLog base s⟩
  else
    ⟨alignLog base s ++ ([⟨base+127,3,[]⟩] ++ repLog base s 0 16),none,[⟨base+132,3,[]⟩]⟩

theorem sampleLogEq {x : Cpu} (h : Public s x) : sampleLog base s = sampleLog base x := by
  simp only [sampleLog,alignLog,setupLog,copyLog,resumeLog,spot,bottom,h.1,h.2.1,
    repLog,show (pointers s).source = (pointers x).source by rw [h.2.1]]

theorem samplePath (e : Entry os base s) (r : CopyCode base s)
    (fit : (pointers s).fits) (g : Checked base s t) :
    ∃ u, SamplePath base t u (sampleLog base s) ∧ u.rip = base+135 ∧ Retained s u := by
  obtain ⟨v,start,h⟩ := alignPath e g
  unfold sampleLog
  by_cases al : (pointers s).source.toNat % 8 = 0
  · rw [if_pos al]
    obtain ⟨w,p,a⟩ := setup e h r al
    obtain ⟨x,run,pc,held⟩ := a.run e r fit al
    obtain ⟨y,tail,rest⟩ := resume e held pc
    exact ⟨y,⟨w,x,start.trans p,by simp [alignLog,setupLog],
      ⟨run,by simp [copyLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers]⟩,
      tail,by simp [resumeLog]⟩,rest⟩
  · rw [if_neg al]
    have pc := h.pc
    rw [if_neg al] at pc
    have p := single127 (s:=v) (h.fixed.code e) pc h.live
    have m : Moving base s (op127 v) 0 16 := by
      refine ⟨?_,h.live,h.df,h.sp,h.key,h.buf,h.pn,?_,?_,h.len⟩
      · change v.rip+3 = _
        rw [pc,BitVec.add_assoc];rfl
      · exact h.dst.trans (BitVec.add_zero _).symm
      · exact h.src.trans (BitVec.add_zero _).symm
    obtain ⟨x,run,last,held⟩ := repPath e h.fixed h.work fit m (by decide) (Quic.Copy.copied_zero _ _ _)
    have tail := single132 (s:=x) (held.stable.code e) last held.live
    refine ⟨op132 x,⟨x,x,start.trans (p.trans run),by simp [alignLog,repLog],rfl,tail,by simp⟩,
      ?_,held.live,held.df,held.sp,held.key,held.buf,held.pn,held.work,held.stable,held.copied⟩
    change x.rip+3 = _
    rw [last,BitVec.add_assoc];rfl

#print axioms samplePath
end Quic.Unprotect.X86_64
