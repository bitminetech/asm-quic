import Proofs.QuicAppKeysX86Setup
namespace Quic.AppKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.AppKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

theorem complete (e : Entry base s) {a b c d h i j k : Cpu} {left right keys next}
    (head : Path base s (startLog base s.regs.rsp) u)
    (mu : Stable (bottom s) 1808 s.mem.read u.mem.read)
    (p : Path base u (clientLog base s.regs.rsp) a) (am : Stable (bottom s) 1808 u.mem.read a.mem.read)
    (l : Secret os link base a b left) (lb : AfterSecret base s a b .client 45)
    (q : Path base b (serverLog base s.regs.rsp) c) (cm : Stable (bottom s) 1808 b.mem.read c.mem.read)
    (r : Secret os link base c d right) (rd : AfterSecret base s c d .server 76)
    (w : Path base d (installLog base s.regs.rsp) h) (hm : Stable (bottom s) 1808 d.mem.read h.mem.read)
    (x : Install os base h i keys) (xi : AfterInstall base s h i)
    (y : Path base i (nextLog base s.regs.rsp) j) (jm : Stable (bottom s) 1808 i.mem.read j.mem.read)
    (z : Next os base j k next) (zk : AfterNext base s j k) :
    Run os link base s ⟨startLog base s.regs.rsp ++ clientLog base s.regs.rsp,left,
      serverLog base s.regs.rsp,right,installLog base s.regs.rsp,keys,nextLog base s.regs.rsp,
      next,popLog base s.regs.rsp⟩ := by
  have one := AppKeys.first e.inputs e.labels e.size (fun a f _ => (am a f).trans (mu a f))
    (smaller e (n:=1528) (by decide)) lb.2
  have two := (one.move e.inputs cm).second e.inputs e.labels e.size
    (smaller e (n:=1528) (by decide)) rd.2
  have active := (two.move e.inputs hm).activate e.inputs (smaller e (n:=1624) (by decide)) xi.2
  have post := (active.move e.inputs jm).finish e.inputs (smaller e (n:=1704) (by decide)) zk.2.2
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e zk.1
  refine ⟨a,b,c,d,h,i,j,k,out,head.trans p,rfl,l,q,rfl,r,w,rfl,x,y,rfl,z,last,rfl,
    live,pc,sp,?_,regs,?_⟩
  · rw [mem];exact ret.trans zk.2.1
  · rw [mem];exact post

theorem equal (os : OS) (link : LinkProfile) (base : Val) : EqualAt os link base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨u,head,ru,mu⟩ := initial e
  obtain ⟨u',head',ru',mu'⟩ := initial f
  obtain ⟨a,p,am,ap⟩ := clientPath e ru
  obtain ⟨a',p',am',ap'⟩ := clientPath f ru'
  obtain ⟨left,b,b',l,l',lb,lb'⟩ := secretPair e f g j pub ap ap'
  obtain ⟨c,q,cm,cq⟩ := serverPath e lb.1
  obtain ⟨c',q',cm',cq'⟩ := serverPath f lb'.1
  obtain ⟨right,d,d',r,r',rd,rd'⟩ := secretPair e f g j pub cq cq'
  obtain ⟨h,w,hm,wh⟩ := installPath e rd.1
  obtain ⟨h',w',hm',wh'⟩ := installPath f rd'.1
  obtain ⟨keys,i,i',x,x',xi,xi'⟩ := installPair e f g j pub wh wh'
  obtain ⟨m,y,mm,ym⟩ := nextPath e xi.1
  obtain ⟨m',y',mm',ym'⟩ := nextPath f xi'.1
  obtain ⟨next,k,k',z,z',zk,zk'⟩ := nextPair e f g j pub ym ym'
  refine ⟨_,complete e head mu p am l lb q cm r rd w hm x xi y mm z zk,?_⟩
  rw [pub.1]
  exact complete f head' mu' p' am' l' lb' q' cm' r' rd' w' hm' x' xi' y' mm' z' zk'

#print axioms equal


end Quic.AppKeys.X86_64
