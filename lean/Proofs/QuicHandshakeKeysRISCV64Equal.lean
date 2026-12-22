import Proofs.QuicHandshakeKeysFinish
import Proofs.QuicHandshakeKeysRISCV64SetupClient
import Proofs.QuicHandshakeKeysRISCV64SetupServer
import Proofs.QuicHandshakeKeysRISCV64SetupInstall
import Proofs.QuicHandshakeKeysRISCV64SetupBegin
import Proofs.QuicHandshakeKeysRISCV64SetupExpand
import Proofs.QuicHandshakeKeysRISCV64SetupMaster
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}

theorem complete (e : Entry p base s perm) {a b c d h i j k i0 j0 v0 w0 : RAMMachine} {left right keys firstLog expanded finalLog}
    (pre : Path base s ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) u)
    (away : ∀ a, ¬within (bottom s) 1856 a → (view p u).byteAt a = (view p s).byteAt a)
    (p0 : Path base u (beginLog base) i0) (m0 : i0.mem = u.mem)
    (l0 : Extract p base i0 j0 perm firstLog) (lu : AfterExtract p base s i0 j0 false 48)
    (path : Path base j0 (clientLog base) a) (am : a.mem = j0.mem)
    (l : Secret p base a b perm left) (lb : AfterSecret p base s a b .client 70)
    (q : Path base b (serverLog base) c) (cm : c.mem = b.mem)
    (r : Secret p base c d perm right) (rd : AfterSecret p base s c d .server 92)
    (w : Path base d (installLog base) h) (hm : h.mem = d.mem)
    (x : Install p base h i perm keys) (xi : AfterInstall p base s h i)
    (y : Path base i (expandLog base) j) (jm : j.mem = i.mem)
    (z : Expand p base j v0 perm expanded) (zv : AfterExpand p base s j v0 144)
    (p1 : Path base v0 (masterLog base) w0) (m1 : w0.mem = v0.mem)
    (l1 : Extract p base w0 k perm finalLog) (zk : AfterExtract p base s w0 k true 158) :
    Run p base s perm ⟨([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++ beginLog base,firstLog,clientLog base,left,serverLog base,right,
      installLog base,keys,expandLog base,expanded,masterLog base,finalLog,restoreLog base (stack s)⟩ := by
  have firstPost := lb.2.2
  have secondPost := rd.2.2
  have installedPost := xi.2.2
  have beginPost := lu.2.2.2
  have expandPost := zv.2.2
  unfold view at beginPost expandPost
  rw [m0] at beginPost
  rw [jm] at expandPost
  obtain ⟨res,pos,ptr,lastPost⟩ := zk
  unfold view at firstPost
  rw [am] at firstPost
  unfold view at secondPost
  rw [cm] at secondPost
  unfold view at installedPost
  rw [hm] at installedPost
  unfold view at lastPost
  rw [m1] at lastPost
  have init := HandshakeKeys.start (len:=count p s) e.inputs e.labels away
    (smaller e (n:=1312) (by decide)) beginPost
  have one := HandshakeKeys.first e.inputs e.labels e.size init
    (smaller e (n:=1632) (by decide)) firstPost
  have two := one.second e.inputs e.labels e.size (smaller e (n:=1632) (by decide)) secondPost
  have active := two.activate e.inputs (smaller e (n:=1744) (by decide)) installedPost
  have ready := active.expand e.inputs e.labels (smaller e (n:=1520) (by decide)) expandPost
  have post := ready.finish e.inputs (smaller e (n:=1312) (by decide)) lastPost
  have written : Written p base s k := ⟨pos,res.sp,res.slots,ptr,post⟩
  obtain ⟨out,last,result⟩ := restorePath e written
  exact ⟨i0,j0,a,b,c,d,h,i,j,v0,w0,k,out,pre.trans p0,rfl,l0,path,rfl,l,q,rfl,r,w,rfl,x,y,rfl,z,p1,rfl,l1,last,rfl,result⟩

theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨u,pre,saved⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨u',pre',saved'⟩ := pushAll f (Nat.le_refl 13)
  obtain ⟨start,away⟩ := initial e saved
  obtain ⟨start',away'⟩ := initial f saved'
  obtain ⟨i0,p0,m0,h0⟩ := beginPath e start saved.pos
  obtain ⟨i0',p0',m0',h0'⟩ := beginPath f start' saved'.pos
  obtain ⟨firstLog,j0,j0',l0,l0',lu,lu'⟩ := extractPair e f g j pub h0 h0'
  obtain ⟨a,path,am,ap⟩ := clientPath e lu.1 lu.2.1
  obtain ⟨a',path',am',ap'⟩ := clientPath f lu'.1 lu'.2.1
  obtain ⟨left,b,b',l,l',lb,lb'⟩ := secretPair e f g j pub ap ap'
  obtain ⟨c,q,cm,cq⟩ := serverPath e lb.1 lb.2.1
  obtain ⟨c',q',cm',cq'⟩ := serverPath f lb'.1 lb'.2.1
  obtain ⟨right,d,d',r,r',rd,rd'⟩ := secretPair e f g j pub cq cq'
  obtain ⟨h,w,hm,wh⟩ := installPath e rd.1 rd.2.1
  obtain ⟨h',w',hm',wh'⟩ := installPath f rd'.1 rd'.2.1
  obtain ⟨keys,i,i',x,x',xi,xi'⟩ := installPair e f g j pub wh wh'
  obtain ⟨m,y,mm,ym⟩ := expandPath e xi.1 xi.2.1
  obtain ⟨m',y',mm',ym'⟩ := expandPath f xi'.1 xi'.2.1
  obtain ⟨expanded,v0,v0',z,z',zv,zv'⟩ := expandPair e f g j pub ym ym'
  obtain ⟨w0,p1,m1,h1⟩ := masterPath e zv.1 zv.2.1
  obtain ⟨w0',p1',m1',h1'⟩ := masterPath f zv'.1 zv'.2.1
  obtain ⟨finalLog,k,k',l1,l1',zk,zk'⟩ := extractPair e f g j pub h1 h1'
  refine ⟨_,complete e pre away p0 m0 l0 lu path am l lb q cm r rd w hm x xi y mm z zv p1 m1 l1 zk,?_⟩
  rw [stack,pub.1]
  exact complete f pre' away' p0' m0' l0' lu' path' am' l' lb' q' cm' r' rd' w' hm' x' xi' y' mm' z' zv' p1' m1' l1' zk'

#print axioms equal


end Quic.HandshakeKeys.RISCV64
