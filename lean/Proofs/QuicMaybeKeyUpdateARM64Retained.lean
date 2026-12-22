import Expected.QuicMaybeKeyUpdateARM64Invoke
import Proofs.QuicKeyUpdateARM64Schedule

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

def Sustained (os : OS) (base : Address) (s : State) (log : Trace) :=
  ∃ out, RunTo os base s out log ∧ Retained s.mem out.mem ∧ (∀ a, clear s a → out.mem.cells a = s.mem.cells a)

theorem sustain (e : Entry base s) {a f g h i j k l m n : State} {cl sv tx rx}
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
    Sustained os base s (schedule base s cl sv tx rx) := by
  obtain ⟨p,q,r,z,p1,p2,p3,p4,p5,save,move⟩ := pre
  have c := smaller e (n:=1408) (by decide)
  have rotated := KeyUpdate.pair e.inputs e.labels save move c af.2.2.1 copied c ij.2.2.1 placed.copy
  have hpEq := nu.2.2.trans ((txPreserves e mn).trans lm.2.2.2)
  have active := (rotated.after e.inputs lm.2.1).activate e.inputs (smaller e (n:=1504) (by decide))
    mn.2.2.2.1 hpEq nu.2.1
  obtain ⟨out,last,live,pc,sp,ret,regs,cs,keep⟩ := endPathRetained e uv.1 uv.2.1 uv.2.2.1
  have post := active.finish e.inputs (smaller e (n:=1680) (by decide)) uv.2.2.2 cs
  refine ⟨out,?_,keep⟩
  exact ⟨p,q,r,z,a,f,g,h,i,j,k,l,m,n,u,v,p1,rfl,p2,saveLength _ _ _ _,p3,rfl,p4,saveLength _ _ _ _,
    p5,rfl,left,fg,rfl,gh,secretLength _ _ _ _,hi,rfl,right,jk,rfl,kl,secretLength _ _ _ _,
    lm.1,rfl,sent,nu.1,rfl,recv,last,rfl,live,pc,sp,ret,regs,post⟩


theorem equalSustained (os : OS) (base : Address) : ∀ s t,
    Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Sustained os base s log ∧ Sustained os base t log := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,pre,pa⟩ := prepare e
  obtain ⟨a',pre',pa'⟩ := prepare f
  obtain ⟨cl,b,b',left,left',ab,ab'⟩ := expandPair e f g j pub pa.toReadyExpand pa'.toReadyExpand
  obtain ⟨c,d,bc,cd,rd⟩ := commitSecret e pa ab
  obtain ⟨c',d',bc',cd',rd'⟩ := commitSecret f pa' ab'
  obtain ⟨h,dh,ph,copy⟩ := again e rd
  obtain ⟨h',dh',ph',copy'⟩ := again f rd'
  obtain ⟨sv,i,i',right,right',hi,hi'⟩ := expandPair e f g j pub ph.toReadyExpand ph'.toReadyExpand
  obtain ⟨k,l,ik,kl,rl⟩ := commitSecret e ph hi
  obtain ⟨k',l',ik',kl',rl'⟩ := commitSecret f ph' hi'
  obtain ⟨m,lm,pm⟩ := selectTx e rl
  obtain ⟨m',lm',pm'⟩ := selectTx f rl'
  obtain ⟨tx,n,n',sent,sent',mn,mn'⟩ := txPair e f g j pub pm pm'
  obtain ⟨u,nu,pu⟩ := refresh e lm mn
  obtain ⟨u',nu',pu'⟩ := refresh f lm' mn'
  obtain ⟨rx,v,v',recv,recv',uv,uv'⟩ := nextPair e f g j pub pu pu'
  refine ⟨_,sustain e pre left ab bc cd dh copy right hi ik kl rl lm sent mn nu recv uv,?_⟩
  rw [common pub]
  exact sustain f pre' left' ab' bc' cd' dh' copy' right' hi' ik' kl' rl' lm' sent' mn' nu' recv' uv'

#print axioms equalSustained
end Quic.KeyUpdate.ARM64
