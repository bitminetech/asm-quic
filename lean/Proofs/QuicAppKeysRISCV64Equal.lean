import Proofs.QuicAppKeysRISCV64SetupClient
import Proofs.QuicAppKeysRISCV64SetupServer
import Proofs.QuicAppKeysRISCV64SetupInstall
import Proofs.QuicAppKeysRISCV64SetupNext
noncomputable section
namespace Quic.AppKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.AppKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}

theorem complete (e : Entry p base s perm) {a b c d h i j k : RAMMachine} {left right keys next}
    (pre : Path base s ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) u)
    (away : Outside (bottom s) 1936 (touches (pointers base s)) (view p s).byteAt (view p u).byteAt)
    (path : Path base u (clientLog base) a) (am : a.mem = u.mem)
    (l : Secret p base a b perm left) (lb : AfterSecret p base s a b .client 50)
    (q : Path base b (serverLog base) c) (cm : c.mem = b.mem)
    (r : Secret p base c d perm right) (rd : AfterSecret p base s c d .server 72)
    (w : Path base d (installLog base) h) (hm : h.mem = d.mem)
    (x : Install p base h i perm keys) (xi : AfterInstall p base s h i)
    (y : Path base i (nextLog base) j) (jm : j.mem = i.mem)
    (z : Next p base j k perm next) (zk : AfterNext p base s j k) :
    Run p base s perm ⟨([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++ clientLog base,left,serverLog base,right,
      installLog base,keys,nextLog base,next,restoreLog base (stack s)⟩ := by
  have firstPost := lb.2.2
  have secondPost := rd.2.2
  have installedPost := xi.2.2
  obtain ⟨pos,sp,slots,ptr,lastPost⟩ := zk
  unfold view at firstPost
  rw [am] at firstPost
  unfold view at secondPost
  rw [cm] at secondPost
  unfold view at installedPost
  rw [hm] at installedPost
  unfold view at lastPost
  rw [jm] at lastPost
  have one := AppKeys.first e.inputs e.labels e.size away
    (smaller e (n:=1632) (by decide)) firstPost
  have two := one.second e.inputs e.labels e.size (smaller e (n:=1632) (by decide)) secondPost
  have active := two.activate e.inputs (smaller e (n:=1744) (by decide)) installedPost
  have post := active.finish e.inputs (smaller e (n:=1824) (by decide)) lastPost
  have written : Written p base s k := ⟨pos,sp,slots,ptr,post⟩
  obtain ⟨out,last,result⟩ := restorePath e written
  exact ⟨a,b,c,d,h,i,j,k,out,pre.trans path,rfl,l,q,rfl,r,w,rfl,x,y,rfl,z,last,rfl,result⟩

theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨u,pre,saved⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨u',pre',saved'⟩ := pushAll f (Nat.le_refl 13)
  obtain ⟨start,away⟩ := initial e saved
  obtain ⟨start',away'⟩ := initial f saved'
  obtain ⟨a,path,am,ap⟩ := clientPath e start saved.pos
  obtain ⟨a',path',am',ap'⟩ := clientPath f start' saved'.pos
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
  refine ⟨_,complete e pre away path am l lb q cm r rd w hm x xi y mm z zk,?_⟩
  rw [stack,pub.1]
  exact complete f pre' away' path' am' l' lb' q' cm' r' rd' w' hm' x' xi' y' mm' z' zk'

#print axioms equal


end Quic.AppKeys.RISCV64
