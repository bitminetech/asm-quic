import Proofs.QuicMaybeKeyUpdateX86Return

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

attribute [local irreducible] Post
variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


open Quic.PhaseStart.X86_64 (Runs runTimer)

theorem active (e : Start base s) (yes : due (control s)) (p : Path base s (front base s) t)
    (r : Started base s t) {log l}
    (exec : Quic.KeyUpdate.X86_64.RunTo os (updatePC base) t u log)
    (h : Changed base s t u) (q : Path base u (timerLog base s.regs.rsp) v)
    (c : Called base s u v) (w : Runs (timerPC base) v x l) :
    Run os base s (.active (front base s) log (timerLog base s.regs.rsp) l (exitLog base s.regs.rsp)) := by
  obtain ⟨out,last,ok,result⟩ := resolve e yes r h c w
  refine ⟨yes,?_,rfl,rfl,t,u,v,x,out,p,exec,q,w,last,ok,result⟩
  have := bounded base s
  simp only [front,List.length_append,List.length_cons,List.length_nil]
  omega

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t e f pub
  have sp := pub.1
  have conn := pub.2.1
  have st := pub.2.2.1
  have gateEq := pub.2.2.2.1
  by_cases yes : due (control s)
  case neg =>
    have no : ¬due (control t) := gateEq ▸ yes
    refine ⟨_,skip e.toStart yes,?_⟩
    rw [show shortLog base s = shortLog base t by unfold shortLog;rw [sp,conn,st,gateEq]]
    exact skip f.toStart no
  have yes' : due (control t) := gateEq ▸ yes
  obtain ⟨a,p,r,g⟩ := prepare e yes
  obtain ⟨b,p',r',g'⟩ := prepare f yes'
  obtain ⟨log,⟨u,exec,df⟩,⟨u',exec',df'⟩⟩ :=
    Quic.KeyUpdate.X86_64.equalSustained os (updatePC base) a b g g'
      (r.public r' e.toStart f.toStart pub)
  have h := r.changed exec df
  have h' := r'.changed exec' df'
  obtain ⟨v,q,c⟩ := startTimer e r h
  obtain ⟨v',q',c'⟩ := startTimer f r' h'
  obtain ⟨_,_,_,entry⟩ := c.entry e
  obtain ⟨_,_,_,entry'⟩ := c'.entry f
  obtain ⟨x,l,w⟩ := runTimer entry
  obtain ⟨x',l',w'⟩ := runTimer entry'
  have same := timerPair c c' e.toStart f.toStart pub w w'
  have head : front base s = front base t := by unfold front inner;rw [sp,conn,st,gateEq]
  refine ⟨_,active e.toStart yes p r exec h q c w,?_⟩
  rw [head,sp,same]
  exact active f.toStart yes' p' r' exec' h' q' c' w'

#print axioms equal
end Quic.MaybeKeyUpdate.X86_64
