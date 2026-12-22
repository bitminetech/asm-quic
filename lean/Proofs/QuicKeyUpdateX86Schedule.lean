import Proofs.QuicKeyUpdateX86End
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


open Quic.ExpandLabel (collect)
open Quic.Copy.X86_64 (Executes)
variable {src : Val} {i k : Nat}

def schedule (base : Val) (s : Cpu) (cl sv : Quic.ExpandLabel.X86_64.Trace)
    (tx : Quic.DeriveKeys.X86_64.Trace) (rx : Quic.NextRxKeys.X86_64.Trace) : Trace :=
  ⟨firstLog base s,copyLog base s (s.regs.rbx+1608) 1944 48,moveLog base s,
    copyLog base s (s.regs.rbx+1896) 1608 48,startLog base s,cl,sealLog base s,
    copyLog base s (work s+32) 1832 32,repeatLog base s,sv,sealLog base s,
    copyLog base s (work s+32) 1864 32,setupLog base s,tx,reloadLog base s,rx,endLog base s⟩

theorem common (pub : Public s t) (base : Val) (cl sv tx rx) :
    schedule base s cl sv tx rx = schedule base t cl sv tx rx := by
  have same := pub.2.2.2
  rw [Quic.NextRxKeys.X86_64.wordRead,Quic.NextRxKeys.X86_64.wordRead] at same
  have roleEq : role (pointers base s) s.mem.read = role (pointers base t) t.mem.read := same
  simp only [pointers,inner,work,pub.1,pub.2.1] at roleEq
  simp only [schedule,firstLog,pushLog,saveAlignLog,saveHeaderLog,copyLog,moveLog,saveReturnLog,
    moveAlignLog,moveHeaderLog,startLog,moveReturnLog,launchLog,labelLog,issueLog,sealLog,sealAlignLog,
    sealHeaderLog,repeatLog,doneLog,sealReturnLog,setupLog,selectLog,txLog,reloadLog,endLog,roleEq,
    field,pointers,inner,work,pub.1,pub.2.1]
  <;> rfl

theorem setupBound (base : Val) (s : Cpu) : (setupLog base s).length ≤ 16 := by
  unfold setupLog doneLog sealReturnLog branchLog selectLog txLog
  split <;> simp

theorem complete (e : Entry base s) {a f g h i j k l m n : Cpu} {cl sv tx rx}
    (pre : Prefix base s a)
    (left : Update os base a f cl) (af : AfterExpand base s a f .client 229)
    (fg : Path base f (sealLog base s) g)
    (gh : Executes (copyPC base) (copyLog base s (work s+32) 1832 32) g h)
    (hi : Path base h (repeatLog base s) i)
    (copied : Copied (bottom s) 1856 (pointers base s) (work s+32) 1832 32 f.mem.read i.mem.read)
    (right : Update os base i j sv) (ij : AfterExpand base s i j .server 229)
    (jk : Path base j (sealLog base s) k)
    (kl : Executes (copyPC base) (copyLog base s (work s+32) 1864 32) k l)
    (placed : Sealed base s j l .server)
    (lm : Selected base s l m) (sent : Call os base m n tx) (mn : AfterTx base s m n)
    (nu : Restored base s n u) (recv : Next os base u v rx) (uv : AfterNext base s u v) :
    Run os base s (schedule base s cl sv tx rx) := by
  obtain ⟨p,q,r,z,p1,p2,p3,p4,p5,save,move⟩ := pre
  have c := scope e
  have rotated := KeyUpdate.pair e.inputs e.labels save move c af.2.1 copied c ij.2.1 placed.copy
  have hpEq := nu.2.2.trans ((txPreserves e mn).trans lm.2.2.2)
  have active := (rotated.after e.inputs lm.2.1).activate e.inputs (smaller e (n:=1528) (by decide))
    mn.2.2 hpEq nu.2.1
  obtain ⟨out,last,live,pc,sp,ret,regs,cs⟩ := endPath e uv
  have post := active.finish e.inputs (smaller e (n:=1704) (by decide)) uv.2.2 cs
  exact ⟨p,q,r,z,a,f,g,h,i,j,k,l,m,n,u,v,out,p1,rfl,p2,copyLength _ _ _ _ _,p3,rfl,p4,copyLength _ _ _ _ _,
    p5,rfl,left,fg,rfl,gh,copyLength _ _ _ _ _,hi,rfl,right,jk,rfl,kl,copyLength _ _ _ _ _,
    lm.1,setupBound _ _,sent,nu.1,rfl,recv,last,rfl,live,pc,sp,ret,regs,post⟩

#print axioms complete
end Quic.KeyUpdate.X86_64
