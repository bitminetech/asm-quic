import Proofs.QuicAppKeysARM64Setup
namespace Quic.AppKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



theorem startFrame (e : Entry base s) :
    Outside (bottom s) 1776 (touches (pointers base s)) s.mem.read8 (saving base s 6).mem.read8 := by
  intro a f _
  have cell : (saves s 6).cells a = s.mem.cells a := by
    apply savedAway s 6 (by decide)
    rintro i hi rfl
    exact slotBusy e hi ((off e).mpr f)
  simp only [saving,Memory.read8,cell]

theorem complete (e : Entry base s) {a b c d h i j k : State} {left right keys next}
    (p : Path base (saving base s 6) (clientLog base) a) (am : a.mem = (saving base s 6).mem)
    (l : Secret os base delta a b left) (lb : AfterSecret base s a b .client (base+48))
    (q : Path base b (serverLog base) c) (cm : c.mem = b.mem)
    (r : Secret os base delta c d right) (rd : AfterSecret base s c d .server (base+68))
    (w : Path base d (installLog base) h) (hm : h.mem = d.mem)
    (x : Install os base h i keys) (xi : AfterInstall base s h i)
    (y : Path base i (nextLog base) j) (jm : j.mem = i.mem)
    (z : Next os base j k next) (zk : AfterNext base s j k) :
    Run os base delta s ⟨prefixLog base s.sp ++ clientLog base,left,serverLog base,right,
      installLog base,keys,nextLog base,next,restoreLog base (stack s)⟩ := by
  have firstPost := lb.2.2
  have secondPost := rd.2.2
  have installedPost := xi.2.2
  obtain ⟨res,atEnd,ptr,lastPost⟩ := zk
  rw [am] at firstPost
  rw [cm] at secondPost
  rw [hm] at installedPost
  rw [jm] at lastPost
  have one := AppKeys.first e.inputs e.labels e.size (startFrame e)
    (smaller e (n:=1504) (by decide)) firstPost
  have two := one.second e.inputs e.labels e.size (smaller e (n:=1504) (by decide)) secondPost
  have active := two.activate e.inputs (smaller e (n:=1600) (by decide)) installedPost
  have post := active.finish e.inputs (smaller e (n:=1680) (by decide)) lastPost
  have written : Written base s k :=
    ⟨atEnd,res.sp,res.live,res.keep,res.image e,res.slots⟩
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e written
  refine ⟨a,b,c,d,h,i,j,k,out,(prefixPath e).trans p,rfl,l,q,rfl,r,w,rfl,x,y,rfl,z,last,rfl,
    live,pc,sp,ret.trans ptr,regs,?_⟩
  rw [mem]
  exact post

theorem equal (os : OS) (base delta : Address) : EqualAt os base delta := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,p,am,ap⟩ := clientPath e (initial e) rfl
  obtain ⟨a',p',am',ap'⟩ := clientPath f (initial f) rfl
  obtain ⟨left,b,b',l,l',lb,lb'⟩ := secretPair e f g j pub ap ap'
  obtain ⟨c,q,cm,cq⟩ := serverPath e lb.1 lb.2.1
  obtain ⟨c',q',cm',cq'⟩ := serverPath f lb'.1 lb'.2.1
  obtain ⟨right,d,d',r,r',rd,rd'⟩ := secretPair e f g j pub cq cq'
  obtain ⟨h,w,hm,wh⟩ := installPath e rd.1 rd.2.1
  obtain ⟨h',w',hm',wh'⟩ := installPath f rd'.1 rd'.2.1
  obtain ⟨keys,i,i',x,x',xi,xi'⟩ := installPair e f g j pub wh wh'
  obtain ⟨m,y,mm,ym⟩ := nextPath e xi.1 xi.2.1
  obtain ⟨m',y',mm',ym'⟩ := nextPath f xi'.1 xi'.2.1
  obtain ⟨next,k,k',z,z',zk,zk'⟩ := nextPair e f g j pub ym ym'
  refine ⟨_,complete e p am l lb q cm r rd w hm x xi y mm z zk,?_⟩
  rw [stack,pub.1]
  exact complete f p' am' l' lb' q' cm' r' rd' w' hm' x' xi' y' mm' z' zk'

#print axioms equal

end Quic.AppKeys.ARM64
