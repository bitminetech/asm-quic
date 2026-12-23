import Expected.QuicUnprotectARM64Outcome
import Proofs.QuicUnprotectARM64Rollback
import Proofs.QuicUnprotectARM64Out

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


open Quic.InstallKeys.ARM64 (wordRead)

def headerLog (base : Address) (s : State) : List Quic.MaskHeader.ARM64.Event :=
  (List.range Quic.MaskHeader.ARM64.words.length).map fun offset =>
    (maskPC base + BitVec.ofNat 64 (4 * offset),
     match offset with
     | 0 => some ((pointers s).hp.sample, 8)
     | 1 => some ((pointers s).count, 8)
     | 11 => some ((pointers s).hp.mask, 8)
     | _ => none,
     if offset = 14 then some ((pointers s).hp.sample, 8) else none)

def tailLog (base : Address) (s : State) : TailTrace :=
  ⟨widthLog base s ++ (pointLog base ++ (firstLog base s ++ (windowLog base s ++
    maskCallLog base))),headerLog base s,sendLog base s⟩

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
    have d : Quic.MaskHeader.ARM64.ptr a 0 = (pointers s).hp.sample := args 0
    have w : Quic.MaskHeader.ARM64.ptr a 1 = (pointers s).count := args 1
    have m : Quic.MaskHeader.ARM64.ptr a 2 = (pointers s).hp.mask := args 2
    have eq : Quic.MaskHeader.ARM64.fixedTrace (maskPC base) a = headerLog base s := by
      unfold Quic.MaskHeader.ARM64.fixedTrace headerLog
      simp only [d,w,m]
      rfl
    rw [eq] at exec
    exact ⟨entry,eq.symm,exec⟩
  exact ⟨a,b,out,width.trans (point.trans (first.trans (window.trans call))),rfl,mask,send,rfl,done⟩

theorem tailLogEq (base : Address) (pub : Public s t) : tailLog base s = tailLog base t := by
  have bufEq : reg s 1 = reg t 1 := congrArg Args.buf pub.2.1
  have workEq : reg s 4 = reg t 4 := congrArg Args.work pub.2.1
  simp only [tailLog,headerLog,widthLog,firstLog,windowLog,window0,window1,window2,window3,stack,
    sendLog,sendLog0,sendLog1,sendLog2,sendLog3,firstOut,pub.2.1,bufEq,workEq,pub.1]

theorem equal (os : OS) (base : Address) : EqualAt os base := by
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
end Quic.Unprotect.ARM64
