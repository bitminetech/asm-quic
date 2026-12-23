import Proofs.QuicUnprotectARM64Loop
import Expected.QuicUnprotectARM64Segment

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


def resumeLog (base : Address) (s : State) : List Event :=
  [⟨base+116,4,[(.read,spot s 1720,8)]⟩,⟨base+120,4,[]⟩]

theorem resume (e : Entry os base s) (h : Sampled s t) (pc : t.pc = base+116) :
    ∃ u, Path (win os) base t (resumeLog base s) u ∧ u.pc = base+172 ∧ Sampled s u := by
  have a := arg104 h.sp
  have perm : t.mem.canRead (t.sp+104) 8 = true := by
    rw [a];exact h.stable.keep.readable _ _ (e.stackRead 1720 8 (by decide))
  have code := h.stable.code e
  let v29 := t
  have c29 := pc
  have p29 := one (s:=v29) (k:=29) code (by decide) c29 h.live (dec29 (win os)) (op29_eq _ _ (stackAlign e h.sp) perm)
  let v30 := op29 v29
  have c30 : v30.pc = base+120 := by
    change v29.pc+4 = _
    rw [c29,BitVec.add_assoc];rfl
  have p30 := one (s:=v30) (k:=30) code (by decide) c30 h.live (dec30 (win os)) (op30_eq _ _)
  change Path _ _ _ [⟨base+116,4,[(.read,t.sp+104,8)]⟩] _ at p29
  rw [a] at p29
  refine ⟨op30 v30,p29.trans p30,?_,h.live,h.sp,h.key,h.buf,h.pn,h.work,h.stable,h.copied⟩
  change v30.pc+52 = _
  rw [c30,BitVec.add_assoc];rfl

def sampleLog (base : Address) (s : State) : SampleTrace :=
  if (pointers s).source.toNat % 8 = 0 then
    ⟨stageLog base s ++ (alignLog base ++ [⟨base+108,4,[]⟩,⟨base+112,4,[]⟩]),some (copyLog base s),resumeLog base s⟩
  else
    ⟨stageLog base s ++ (alignLog base ++ loopLog base s),none,[]⟩

theorem sampleLogEq {x : State} (h : Public s x) : sampleLog base s = sampleLog base x := by
  simp only [sampleLog,stageLog,alignLog,copyLog,resumeLog,spot,bottom,h.1,h.2.1,
    loopLog,chunkLog]

theorem samplePath (e : Entry os base s) (r : CopyCode base s)
    (fit : (pointers s).fits) (g : Checked base s t) :
    ∃ u, SamplePath os base t u (sampleLog base s) ∧ u.pc = base+172 ∧ Sampled s u := by
  obtain ⟨v,start,pc,hv⟩ := stage e g
  obtain ⟨w,test,h,branch⟩ := alignPath e hv pc
  unfold sampleLog
  by_cases al : (pointers s).source.toNat % 8 = 0
  · rw [if_pos al] at branch ⊢
    let v27 := w
    have c27 := branch
    have code := h.fixed.code e
    have p27 := one (s:=v27) (k:=27) code (by decide) c27 h.live (dec27 (win os)) (op27_eq _ _)
    let v28 := op27 v27
    have c28 : v28.pc = base+112 := by
      change v27.pc+4 = _
      rw [c27,BitVec.add_assoc];rfl
    have p28 := one (s:=v28) (k:=28) code (by decide) c28 h.live (dec28 (win os)) (op28_eq _ _)
    let a := op28 v28
    have entry : a.pc = copyPC base := by
      change v28.pc+(-5184) = _
      rw [c28,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
    have lr : reg a 30 = base+116 := by
      change v28.pc+4 = _
      rw [c28,BitVec.add_assoc];rfl
    have held : Held s a :=
      ⟨h.live,h.sp,h.key,h.buf,h.pn,h.work,h.fixed,h.dst,h.src,h.count⟩
    obtain ⟨b,run,ret,hb⟩ := copiedPath e r fit held entry lr (arg96 h.sp)
    obtain ⟨y,tail,rest⟩ := resume e hb ret
    exact ⟨y,⟨a,b,start.trans (test.trans (p27.trans p28)),by simp [stageLog,alignLog],
      ⟨run,by simp [copyLog,Quic.Copy.ARM64.expectedTrace,Quic.Copy.ARM64.loopTrace,
        Quic.Copy.ARM64.coreTrace,Quic.Copy.ARM64.chunkWidth]⟩,
      tail,by simp [resumeLog]⟩,rest⟩
  · rw [if_neg al] at branch ⊢
    obtain ⟨x,run,done⟩ := loopPath e fit h branch
    exact ⟨x,⟨x,x,start.trans (test.trans run),by simp [stageLog,alignLog,loopLog,chunkLog],
      rfl,.done _,by simp⟩,done⟩

#print axioms samplePath
end Quic.Unprotect.ARM64
