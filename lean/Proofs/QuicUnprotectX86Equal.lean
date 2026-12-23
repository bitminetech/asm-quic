import Expected.QuicUnprotectX86Outcome
import Proofs.QuicUnprotectX86Rollback
import Proofs.QuicUnprotectX86Out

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


open Quic.InstallKeys.X86_64 (wordRead)

def headerLog (base : Val) (s : Cpu) : List Quic.MaskHeader.X86_64.Event :=
  Quic.MaskHeader.X86_64.sites.map fun i =>
    (maskPC base + BitVec.ofNat 64 i,
     match i with
     | 0 => some ((pointers s).hp.sample, 8)
     | 3 => some ((pointers s).count, 8)
     | 43 => some ((pointers s).hp.mask, 8)
     | 54 => some (spot s 1616, 8)
     | _ => none,
     if i = 49 then some ((pointers s).hp.sample, 8) else none)

def tailLog (base : Val) (s : Cpu) : TailTrace :=
  ⟨widthLog base s ++ (pointLog base s ++ (firstLog base s ++ (windowLog base s ++
    maskCallLog base s))),headerLog base s,sendLog base s⟩

theorem tailPath (e : Entry os base s) (g : MaskCode base s)
    (fit : (pointers s).fits) (h : Resumed base s t) :
    TailPath os base s t (tailLog base s) := by
  obtain ⟨_,width,h0⟩ := widthPath e h fit
  obtain ⟨_,point,h1⟩ := pointPath e h0
  obtain ⟨_,first,h2⟩ := firstPath e fit h1
  obtain ⟨_,window,h3⟩ := windowPath e fit h2
  obtain ⟨a,b,call,entry,exec,args,h4⟩ := afterMask e g h3
  obtain ⟨out,send,done⟩ := sendPath e fit h4
  have mask : MaskRun base s a b (headerLog base s) := by
    have eq : Quic.MaskHeader.X86_64.fixedTrace (maskPC base) a = headerLog base s := by
      unfold Quic.MaskHeader.X86_64.fixedTrace headerLog
      simp only [args.dst,args.count,args.mask,args.sp]
      rfl
    rw [eq] at exec
    exact ⟨entry,eq.symm,exec⟩
  exact ⟨a,b,out,width.trans (point.trans (first.trans (window.trans call))),rfl,mask,send,rfl,done⟩

theorem tailLogEq (base : Val) (pub : Public s t) : tailLog base s = tailLog base t := by
  have bufEq : s.regs.rsi = t.regs.rsi := congrArg Args.buf pub.2.1
  have workEq : s.regs.r8 = t.regs.r8 := congrArg Args.work pub.2.1
  simp only [tailLog,headerLog,widthLog,firstLog,windowLog,pointLog,maskCallLog,spot,bottom,
    sendLog,sendStart,firstOut,pub.2.1,bufEq,workEq,pub.1]

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t l k left right pub
  obtain ⟨e,g,c,m⟩ := left
  obtain ⟨f,j,d,n⟩ := right
  by_cases fit : (pointers s).fits
  · have fit' : (pointers t).fits := pub.2.1 ▸ fit
    obtain ⟨log,⟨u,path,hu⟩,⟨v,other,hv⟩⟩ := pairedHp e f g j c d fit pub
    have endPath := tailPath e m fit hu
    rw [tailLogEq base pub] at endPath
    exact ⟨.full log (tailLog base t),⟨fit,u,path,endPath⟩,⟨fit',v,other,tailPath f n fit' hv⟩⟩
  · have bad : ¬(pointers t).fits := pub.2.1 ▸ fit
    obtain ⟨log,bound,a,b⟩ := pairedRollback e f fit pub
    exact ⟨.short log,⟨fit,bound,a⟩,⟨bad,bound,b⟩⟩

#print axioms equal
end Quic.Unprotect.X86_64
