import Proofs.QuicHandshakeKeysARM64Setup
namespace Quic.HandshakeKeys.ARM64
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
    ∀ a, ¬within (bottom s) 1696 a → (saving base s 6).mem.read8 a = s.mem.read8 a := by
  intro a f
  have cell : (saves s 6).cells a = s.mem.cells a := by
    apply savedAway s 6 (by decide)
    rintro i hi rfl
    exact slotBusy e hi ((off e).mpr f)
  simp only [saving,Memory.read8,cell]

theorem complete (e : Entry base s) {a b c d h i j k t u v w : State} {left right keys firstLog expanded finalLog}
    (p0 : Path base (saving base s 6) (beginLog base) t) (tm : t.mem = (saving base s 6).mem)
    (l0 : Extract os base t u firstLog) (lu : AfterExtract base s t u false (base+44))
    (p : Path base u (clientLog base) a) (am : a.mem = u.mem)
    (l : Secret os base delta a b left) (lb : AfterSecret base s a b .client (base+64))
    (q : Path base b (serverLog base) c) (cm : c.mem = b.mem)
    (r : Secret os base delta c d right) (rd : AfterSecret base s c d .server (base+84))
    (mid : Path base d (installLog base) h) (hm : h.mem = d.mem)
    (x : Install os base h i keys) (xi : AfterInstall base s h i)
    (y : Path base i (expandLog base) j) (jm : j.mem = i.mem)
    (z : Expand os base j v expanded) (zv : AfterExpand base s j v (base+132))
    (p1 : Path base v (masterLog base) w) (wm : w.mem = v.mem)
    (l1 : Extract os base w k finalLog) (zk : AfterExtract base s w k true (base+148)) :
    Run os base delta s ⟨prefixLog base s.sp ++ beginLog base,firstLog,clientLog base,left,serverLog base,right,
      installLog base,keys,expandLog base,expanded,masterLog base,finalLog,
      restoreLog base (stack s)⟩ := by
  have beginPost := lu.2.2.2
  have expansion := zv.2.2
  rw [tm] at beginPost
  rw [jm] at expansion
  have firstPost := lb.2.2
  have secondPost := rd.2.2
  have installedPost := xi.2.2
  obtain ⟨res,atEnd,ptr,lastPost⟩ := zk
  rw [am] at firstPost
  rw [cm] at secondPost
  rw [hm] at installedPost
  rw [wm] at lastPost
  have beginState := HandshakeKeys.start (len:=count s) e.inputs e.labels (startFrame e)
    (smaller e (n:=1200) (by decide)) beginPost
  have one := HandshakeKeys.first e.inputs e.labels e.size beginState
    (smaller e (n:=1504) (by decide)) firstPost
  have two := one.second e.inputs e.labels e.size (smaller e (n:=1504) (by decide)) secondPost
  have active := two.activate e.inputs (smaller e (n:=1600) (by decide)) installedPost
  have ready := active.expand e.inputs e.labels (smaller e (n:=1408) (by decide)) expansion
  have post := ready.finish e.inputs (smaller e (n:=1200) (by decide)) lastPost
  have written : Written base s k :=
    ⟨atEnd,res.sp,res.live,res.keep,res.image e,res.slots⟩
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e written
  refine ⟨t,u,a,b,c,d,h,i,j,v,w,k,out,(prefixPath e).trans p0,rfl,l0,p,rfl,l,q,rfl,r,mid,rfl,x,y,rfl,z,p1,rfl,l1,last,rfl,
    live,pc,sp,ret.trans ptr,regs,?_⟩
  rw [mem]
  exact post

theorem equal (os : OS) (base delta : Address) : EqualAt os base delta := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨t0,p0,tm,tp⟩ := beginPath e (initial e) rfl
  obtain ⟨t0',p0',tm',tp'⟩ := beginPath f (initial f) rfl
  obtain ⟨firstLog,u,u',l0,l0',lu,lu'⟩ := extractPair e f g j pub tp tp'
  obtain ⟨a,p,am,ap⟩ := clientPath e lu.1 lu.2.1
  obtain ⟨a',p',am',ap'⟩ := clientPath f lu'.1 lu'.2.1
  obtain ⟨left,b,b',l,l',lb,lb'⟩ := secretPair e f g j pub ap ap'
  obtain ⟨c,q,cm,cq⟩ := serverPath e lb.1 lb.2.1
  obtain ⟨c',q',cm',cq'⟩ := serverPath f lb'.1 lb'.2.1
  obtain ⟨right,d,d',r,r',rd,rd'⟩ := secretPair e f g j pub cq cq'
  obtain ⟨h,w,hm,wh⟩ := installPath e rd.1 rd.2.1
  obtain ⟨h',w',hm',wh'⟩ := installPath f rd'.1 rd'.2.1
  obtain ⟨keys,i,i',x,x',xi,xi'⟩ := installPair e f g j pub wh wh'
  obtain ⟨m,y,mm,ym⟩ := expandPath e xi.1 xi.2.1
  obtain ⟨m',y',mm',ym'⟩ := expandPath f xi'.1 xi'.2.1
  obtain ⟨expanded,v,v',z,z',zv,zv'⟩ := expandPair e f g j pub ym ym'
  obtain ⟨w1,p1,wm,wp⟩ := masterPath e zv.1 zv.2.1
  obtain ⟨w1',p1',wm',wp'⟩ := masterPath f zv'.1 zv'.2.1
  obtain ⟨finalLog,k,k',l1,l1',zk,zk'⟩ := extractPair e f g j pub wp wp'
  refine ⟨_,complete e p0 tm l0 lu p am l lb q cm r rd w hm x xi y mm z zv p1 wm l1 zk,?_⟩
  rw [stack,pub.1]
  exact complete f p0' tm' l0' lu' p' am' l' lb' q' cm' r' rd' w' hm' x' xi' y' mm' z' zv' p1' wm' l1' zk'

#print axioms equal

end Quic.HandshakeKeys.ARM64
