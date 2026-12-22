import Proofs.QuicMaybeKeyUpdateX86NextDirection
import Expected.QuicMaybeKeyUpdateX86Invoke
import Proofs.QuicKeyUpdateX86Equal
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


theorem nextPairDF (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : ReadyNext base s t) (q : ReadyNext base x y) :
    ∃ log u v, Next os base t u log ∧ Next os base y v log ∧
      AfterNext base s t u ∧ AfterNext base x y v ∧
      u.flags.df = false ∧ v.flags.df = false := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,df⟩,⟨v,z,df'⟩⟩ := Quic.NextRxKeys.X86_64.equalSustainedDF os
    (nextPC base) t y l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z,df,df'⟩


def Sustained (os : OS) (base : Val) (s : Cpu) (log : Trace) :=
  ∃ out, RunTo os base s out log ∧ out.flags.df = false

theorem sustain (e : Entry base s) {a f g h i j k l m n : Cpu} {cl sv tx rx}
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
    (nu : Restored base s n u) (recv : Next os base u v rx) (uv : AfterNext base s u v) (df : v.flags.df = false) :
    Sustained os base s (schedule base s cl sv tx rx) := by
  obtain ⟨p,q,r,z,p1,p2,p3,p4,p5,save,move⟩ := pre
  have c := scope e
  have rotated := KeyUpdate.pair e.inputs e.labels save move c af.2.1 copied c ij.2.1 placed.copy
  have hpEq := nu.2.2.trans ((txPreserves e mn).trans lm.2.2.2)
  have active := (rotated.after e.inputs lm.2.1).activate e.inputs (smaller e (n:=1528) (by decide))
    mn.2.2 hpEq nu.2.1
  obtain ⟨out,last,live,pc,sp,ret,regs,cs,eq⟩ := endPathDF e uv
  have post := active.finish e.inputs (smaller e (n:=1704) (by decide)) uv.2.2 cs
  refine ⟨out,?_,eq.trans df⟩
  exact ⟨p,q,r,z,a,f,g,h,i,j,k,l,m,n,u,v,p1,rfl,p2,copyLength _ _ _ _ _,p3,rfl,p4,copyLength _ _ _ _ _,
    p5,rfl,left,fg,rfl,gh,copyLength _ _ _ _ _,hi,rfl,right,jk,rfl,kl,copyLength _ _ _ _ _,
    lm.1,setupBound _ _,sent,nu.1,rfl,recv,last,rfl,live,pc,sp,ret,regs,post⟩


theorem equalSustained (os : OS) (base : Val) : ∀ s t,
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
  obtain ⟨rx,v,v',recv,recv',uv,uv',df,df'⟩ := nextPairDF e f g j pub pu pu'
  refine ⟨_,sustain e pre left ab bc cd dh copy right hi ik kl rl lm sent mn nu recv uv df,?_⟩
  rw [common pub]
  exact sustain f pre' left' ab' bc' cd' dh' copy' right' hi' ik' kl' rl' lm' sent' mn' nu' recv' uv' df'

#print axioms equalSustained
end Quic.KeyUpdate.X86_64
