import Proofs.QuicKeyUpdateARM64Begin
import Proofs.QuicKeyUpdateARM64Tx
import Proofs.QuicKeyUpdateARM64Reload
import Proofs.QuicKeyUpdateARM64End
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}



open Quic.ExpandLabel (collect)
open Quic.Copy.ARM64 (Executes)

def setupLog (base : Address) (s : State) :=
  doneLog base (inner s) ++ txLog base (reg s 19) (inner s)

def Selected (base : Address) (s t u : State) :=
  Path base t (setupLog base s) u ∧ Outside (bottom s) 1824 t.mem.read8 u.mem.read8 ∧
    reg u 21 = reg s 19+1336 ∧ collect u.mem.read8 (inner s) 16 = collect u.mem.read8 (hp s) 16

theorem selectTx (e : Entry base s) (h : Sealed base s t u .server) :
    ∃ v, Selected base s u v ∧ ReadyTx base s v := by
  obtain ⟨a,done,pc,resident,mem,sp⟩ := donePath e h.toResident h.pc h.count
  obtain ⟨v,path,out,ready,space,kept⟩ := txPath e resident pc (sp.trans h.space)
  rw [mem] at out
  exact ⟨v,⟨done.trans path,out,space,kept⟩,ready⟩

def Restored (base : Address) (s t u : State) :=
  Path base t (reloadLog base (reg s 19) (inner s)) u ∧
  Change (bottom s) 1824 (pointers base s) 1688 16 t.mem.read8 u.mem.read8 ∧
  collect u.mem.read8 (hp s) 16 = collect t.mem.read8 (inner s) 16

theorem refresh (e : Entry base s) {w : State} (a : Selected base s w t) (h : AfterTx base s t u) :
    ∃ v, Restored base s u v ∧ ReadyNext base s v := by
  obtain ⟨v,path,changed,ready,kept⟩ := reloadPath e h.1 h.2.1 (h.2.2.1.trans a.2.2.1)
  exact ⟨v,⟨path,changed,kept⟩,ready⟩

def schedule (base : Address) (s : State) (cl sv : Quic.ExpandLabel.ARM64.Trace)
    (tx : Quic.DeriveKeys.ARM64.Trace) (rx : Quic.NextRxKeys.ARM64.Trace) : Trace :=
  ⟨firstLog base s,copyLog base s (reg s 19+1608) 1944 48,moveLog base (inner s),
    copyLog base s (reg s 19+1896) 1608 48,startLog base (inner s),cl,sealLog base (inner s),
    copyLog base s (inner s) 1832 32,repeatLog base (inner s),sv,sealLog base (inner s),
    copyLog base s (inner s) 1864 32,setupLog base s,tx,reloadLog base (reg s 19) (inner s),rx,
    endLog base (reg s 19) (stack s)⟩

theorem common (pub : Public s t) (base : Address) (cl sv tx rx) :
    schedule base s cl sv tx rx = schedule base t cl sv tx rx := by
  simp only [schedule,firstLog,copyLog,setupLog,field,pointers,inner,stack,pub.1,pub.2.1]

theorem complete (e : Entry base s) {a f g h i j k l m n : State} {cl sv tx rx}
    (pre : Prepared base s a)
    (left : Update os base a f cl) (af : AfterExpand base s a f .client (base+280))
    (fg : Path base f (sealLog base (inner s)) g)
    (gh : Executes (copyPC base) (copyLog base s (inner s) 1832 32) g h)
    (hi : Path base h (repeatLog base (inner s)) i)
    (copied : Copied (bottom s) 1824 (pointers base s) (inner s) 1832 32 f.mem.read8 i.mem.read8)
    (right : Update os base i j sv) (ij : AfterExpand base s i j .server (base+280))
    (jk : Path base j (sealLog base (inner s)) k)
    (kl : Executes (copyPC base) (copyLog base s (inner s) 1864 32) k l)
    (placed : Sealed base s j l .server)
    (lm : Selected base s l m) (sent : Call os base m n tx) (mn : AfterTx base s m n)
    (nu : Restored base s n u) (recv : Next os base u v rx) (uv : AfterNext base s u v) :
    Run os base s (schedule base s cl sv tx rx) := by
  obtain ⟨p,q,r,z,p1,p2,p3,p4,p5,save,move⟩ := pre
  have c := smaller e (n:=1408) (by decide)
  have rotated := KeyUpdate.pair e.inputs e.labels save move c af.2.2.1 copied c ij.2.2.1 placed.copy
  have hpEq := nu.2.2.trans ((txPreserves e mn).trans lm.2.2.2)
  have active := (rotated.after e.inputs lm.2.1).activate e.inputs (smaller e (n:=1504) (by decide))
    mn.2.2.2.1 hpEq nu.2.1
  obtain ⟨out,last,live,pc,sp,ret,regs,cs⟩ := endPath e uv.1 uv.2.1 uv.2.2.1
  have post := active.finish e.inputs (smaller e (n:=1680) (by decide)) uv.2.2.2 cs
  exact ⟨p,q,r,z,a,f,g,h,i,j,k,l,m,n,u,v,out,p1,rfl,p2,saveLength _ _ _ _,p3,rfl,p4,saveLength _ _ _ _,
    p5,rfl,left,fg,rfl,gh,secretLength _ _ _ _,hi,rfl,right,jk,rfl,kl,secretLength _ _ _ _,
    lm.1,rfl,sent,nu.1,rfl,recv,last,rfl,live,pc,sp,ret,regs,post⟩

#print axioms complete
end Quic.KeyUpdate.ARM64
