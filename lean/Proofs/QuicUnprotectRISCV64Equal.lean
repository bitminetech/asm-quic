import Expected.QuicUnprotectRISCV64Outcome
import Proofs.QuicUnprotectRISCV64Rollback
import Proofs.QuicUnprotectRISCV64Out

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





open Quic.InstallKeys.RISCV64 (wordRead)

def headerLog (base : Address) (s : RAMMachine) : List Quic.MaskHeader.RISCV64.Event :=
  Quic.MaskHeader.RISCV64.sites.map fun i =>
    (maskPC base + BitVec.ofNat 64 i,
     match i with
     | 0 => some ((pointers s).hp.sample, 8)
     | 4 => some ((pointers s).count, 8)
     | 36 => some ((pointers s).hp.mask, 8)
     | _ => none,
     if i = 48 then some ((pointers s).hp.sample, 8) else none)

def tailLog (base : Address) (s : RAMMachine) : TailTrace :=
  ⟨widthLog base s ++ (pointLog base ++ (firstLog base s ++ (windowLog base s ++
    [quiet base 272]))),headerLog base s,sendLog base s⟩

theorem tailPath (e : Entry p base s perm) (g : MaskCode p base s)
    (fit : (pointers s).fits) (h : Resumed p base s t) :
    TailPath p base s t (tailLog base s) := by
  obtain ⟨_,width,h0⟩ := widthPath e h fit
  obtain ⟨_,point,h1⟩ := pointPath e h0
  obtain ⟨_,first,h2⟩ := firstPath e fit h1
  obtain ⟨_,window,h3⟩ := windowPath e fit h2
  obtain ⟨a,b,upper,status,mode,call,entry,exec,h4⟩ := afterMask e g h3
  obtain ⟨out,send,done⟩ := sendPath e fit h4
  have mask : MaskRun p base s a b (headerLog base s) := by
    exact ⟨upper,status,mode,entry,rfl,exec⟩
  exact ⟨a,b,out,width.trans (point.trans (first.trans (window.trans call))),rfl,mask,send,rfl,done⟩

theorem tailLogEq (base : Address) (pub : Public s t) : tailLog base s = tailLog base t := by
  have bufEq : buf s = buf t := congrArg Args.buf pub.2.1
  have workEq : work s = work t := congrArg Args.work pub.2.1
  simp only [tailLog,headerLog,widthLog,firstLog,windowLog,window0,window1,window2,window3,stack,
    sendLog,sendLog0,sendLog1,sendLog2,sendLog3,firstOut,pub.2.1,bufEq,workEq,pub.1]

theorem equal (p : Placement) (base : Address) : EqualAt p base := by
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
end Quic.Unprotect.RISCV64
