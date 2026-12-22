import Proofs.QuicKeyUpdateRISCV64Select
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.Copy.RISCV64 (ObservedReplay)

def schedule (p : Placement) (base : Address) (s : RAMMachine) (cl sv : Quic.ExpandLabel.RISCV64.Trace)
    (tx : Quic.DeriveKeys.RISCV64.Trace) (rx : Quic.NextRxKeys.RISCV64.Trace) : Trace :=
  ⟨firstLog base s,copyLog base s (conn s+1608) 1944 48,promoteLog base s,
    copyLog base s (conn s+1896) 1608 48,startLog base s,cl,sealLog base s,
    copyLog base s (tmp s) 1832 32,repeatLog base s,sv,sealLog base s,
    copyLog base s (tmp s) 1864 32,setupLog p base s,tx,reloadLog base s,rx,
    counterLog base s ++ restoreLog base (stack s)⟩

theorem common (pub : Public p s t) (base : Address) (cl sv tx rx) :
    schedule p base s cl sv tx rx = schedule p base t cl sv tx rx := by
  have same : role (pointers base s) (view p s).byteAt = role (pointers base t) (view p t).byteAt :=
    pub.2.2.2
  simp only [schedule,firstLog,saveLog,copyLog,promoteLog,savedLog,moveLog,startLog,movedLog,
    sealLog,repeatLog,againLog,setupLog,roleLog,txLog,reloadLog,counterLog,same,tmp,stack,pub.1,pub.2.1]

theorem complete (e : Entry p base s perm) {a f g h i j k l m n : RAMMachine} {cl sv tx rx}
    (pre : Prefix p base s a)
    (left : Update p base a f perm cl) (af : AfterExpand p base s a f .client 236)
    (fg : Path base f (sealLog base s) g)
    (gh : ObservedReplay g (copyLog base s (tmp s) 1832 32) h)
    (hi : Path base h (repeatLog base s) i)
    (copied : Copied (bottom s) 1984 (pointers base s) (tmp s) 1832 32 (view p f).byteAt (view p i).byteAt)
    (right : Update p base i j perm sv) (ij : AfterExpand p base s i j .server 236)
    (jk : Path base j (sealLog base s) k)
    (kl : ObservedReplay k (copyLog base s (tmp s) 1864 32) l)
    (placed : Sealed p base s j l .server)
    (lm : Selected p base s l m) (sent : Call p base m n perm tx) (mn : AfterTx p base s m n)
    (nu : Restored p base s n u) (recv : Next p base u v perm rx) (uv : AfterNext p base s u v) :
    Run p base s perm (schedule p base s cl sv tx rx) := by
  obtain ⟨w,q,r,z,p1,p2,p3,p4,p5,save,move⟩ := pre
  have c := smaller e (n:=1520) (by decide)
  have rotated := KeyUpdate.pair e.inputs e.labels save move c af.2.2.1 copied c ij.2.2.1 placed.copy
  have keep := lm.2.2.1.readEq (e.inputs.span (i:=1688) (k:=16) (by decide) (by decide))
  have hp := nu.2.2.trans ((txPreserves e mn).trans (lm.2.2.2.trans keep.symm))
  have active := (rotated.after e.inputs lm.2.2.1).activate e.inputs (smaller e (n:=1632) (by decide))
    mn.2.2.2 hp nu.2.1
  obtain ⟨pos,sp,owner,slots,result,post⟩ := uv
  obtain ⟨y,counters,exit,tail,changed⟩ := counterPath e ⟨sp,owner,slots,result⟩ pos
  have effect := active.finish e.inputs (smaller e (n:=1824) (by decide)) post changed
  obtain ⟨out,last,pc,stackEq,regs,ret,final,frame⟩ := restorePath e ⟨exit,tail.sp,tail.slots,tail.result,effect⟩
  exact ⟨w,q,r,z,a,f,g,h,i,j,k,l,m,n,u,v,out,p1,rfl,p2,saveLength _ _ _ _,p3,rfl,p4,saveLength _ _ _ _,
    p5,rfl,left,fg,rfl,gh,secretLength _ _ _ _,hi,rfl,right,jk,rfl,kl,secretLength _ _ _ _,
    lm.1,setupBound _ _ _,sent,nu.1,rfl,recv,counters.trans last,rfl,pc,stackEq,regs,ret,final,frame⟩

#print axioms complete

end Quic.KeyUpdate.RISCV64
