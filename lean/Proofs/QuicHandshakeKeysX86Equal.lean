import Proofs.QuicHandshakeKeysX86Setup
namespace Quic.HandshakeKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

theorem complete (e : Entry base s) {a b c d h i j k i0 j0 v0 w0 : Cpu} {left right keys firstLog expanded finalLog}
    (head : Path base s (startLog base s.regs.rsp) u)
    (mu : Stable (bottom s) 1728 s.mem.read u.mem.read)
    (p0 : Path base u (beginLog base s.regs.rsp) i0) (m0 : Stable (bottom s) 1728 u.mem.read i0.mem.read)
    (l0 : Extract os base i0 j0 firstLog) (lu : AfterExtract base s i0 j0 false 34)
    (p : Path base j0 (clientLog base s.regs.rsp) a) (am : Stable (bottom s) 1728 j0.mem.read a.mem.read)
    (l : Secret os link base a b left) (lb : AfterSecret base s a b .client 59)
    (q : Path base b (serverLog base s.regs.rsp) c) (cm : Stable (bottom s) 1728 b.mem.read c.mem.read)
    (r : Secret os link base c d right) (rd : AfterSecret base s c d .server 87)
    (w : Path base d (installLog base s.regs.rsp) h) (hm : Stable (bottom s) 1728 d.mem.read h.mem.read)
    (x : Install os base h i keys) (xi : AfterInstall base s h i)
    (y : Path base i (expandLog base s.regs.rsp) j) (jm : Stable (bottom s) 1728 i.mem.read j.mem.read)
    (z : Expand os base j v0 expanded) (zv : AfterExpand base s j v0 155)
    (p1 : Path base v0 (masterLog base s.regs.rsp) w0) (m1 : Stable (bottom s) 1728 v0.mem.read w0.mem.read)
    (l1 : Extract os base w0 k finalLog) (zk : AfterExtract base s w0 k true 176) :
    Run os link base s ⟨startLog base s.regs.rsp ++ beginLog base s.regs.rsp,firstLog,clientLog base s.regs.rsp,left,
      serverLog base s.regs.rsp,right,installLog base s.regs.rsp,keys,expandLog base s.regs.rsp,
      expanded,masterLog base s.regs.rsp,finalLog,popLog base s.regs.rsp⟩ := by
  have less (n : Nat) (fit : n ≤ 1624) : Covers (bottom s) 1728 (low s n) n := by
    intro a ha
    apply smaller e fit
    unfold within at *
    omega
  have init := HandshakeKeys.start (len:=count s) e.inputs e.labels (fun a f => (m0 a f).trans (mu a f))
    (less 1224 (by decide)) lu.2.2
  have one := HandshakeKeys.first e.inputs e.labels e.size (init.move e.inputs am)
    (smaller e (n:=1528) (by decide)) lb.2
  have two := (one.move e.inputs cm).second e.inputs e.labels e.size
    (smaller e (n:=1528) (by decide)) rd.2
  have active := (two.move e.inputs hm).activate e.inputs (smaller e (n:=1624) (by decide)) xi.2
  have exp := (active.move e.inputs jm).expand e.inputs e.labels (less 1432 (by decide)) zv.2
  have post := (exp.move e.inputs m1).finish e.inputs (less 1224 (by decide)) zk.2.2
  have written : Written base s k := ⟨zk.1.1.image e,zk.1.1.live,zk.1.2.1,zk.1.2.2,zk.1.1.stack⟩
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e written
  refine ⟨i0,j0,a,b,c,d,h,i,j,v0,w0,k,out,head.trans p0,rfl,l0,p,rfl,l,q,rfl,r,w,rfl,x,y,rfl,z,p1,rfl,l1,last,rfl,
    live,pc,sp,ret.trans zk.2.1,regs,?_⟩
  rw [mem];exact post

theorem equal (os : OS) (link : LinkProfile) (base : Val) : EqualAt os link base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨u,head,ru,mu⟩ := initial e
  obtain ⟨u',head',ru',mu'⟩ := initial f
  obtain ⟨i0,p0,m0,h0⟩ := beginPath e ru
  obtain ⟨i0',p0',m0',h0'⟩ := beginPath f ru'
  obtain ⟨firstLog,j0,j0',l0,l0',lu,lu'⟩ := extractPair e f g j pub h0 h0'
  obtain ⟨a,p,am,ap⟩ := clientPath e lu.1
  obtain ⟨a',p',am',ap'⟩ := clientPath f lu'.1
  obtain ⟨left,b,b',l,l',lb,lb'⟩ := secretPair e f g j pub ap ap'
  obtain ⟨c,q,cm,cq⟩ := serverPath e lb.1
  obtain ⟨c',q',cm',cq'⟩ := serverPath f lb'.1
  obtain ⟨right,d,d',r,r',rd,rd'⟩ := secretPair e f g j pub cq cq'
  obtain ⟨h,w,hm,wh⟩ := installPath e rd.1
  obtain ⟨h',w',hm',wh'⟩ := installPath f rd'.1
  obtain ⟨keys,i,i',x,x',xi,xi'⟩ := installPair e f g j pub wh wh'
  obtain ⟨m,y,mm,ym⟩ := expandPath e xi.1
  obtain ⟨m',y',mm',ym'⟩ := expandPath f xi'.1
  obtain ⟨expanded,v0,v0',z,z',zv,zv'⟩ := expandPair e f g j pub ym ym'
  obtain ⟨w0,p1,m1,h1⟩ := masterPath e zv.1
  obtain ⟨w0',p1',m1',h1'⟩ := masterPath f zv'.1
  obtain ⟨finalLog,k,k',l1,l1',zk,zk'⟩ := extractPair e f g j pub h1 h1'
  refine ⟨_,complete e head mu p0 m0 l0 lu p am l lb q cm r rd w hm x xi y mm z zv p1 m1 l1 zk,?_⟩
  rw [pub.1]
  exact complete f head' mu' p0' m0' l0' lu' p' am' l' lb' q' cm' r' rd' w' hm' x' xi' y' mm' z' zv' p1' m1' l1' zk'

#print axioms equal


end Quic.HandshakeKeys.X86_64
