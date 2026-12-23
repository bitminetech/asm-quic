import Proofs.QuicInitialDeriveX86Equal
import Expected.QuicInitialKeysX86Child
namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}


variable {s' t' : Cpu} {done' : List UInt8}


theorem completeTo (e : Entry os base s) {front : Front} {client server : SideLog}
    (first : Start os base s front t)
    (left : SideRun os base t t' client) (right : SideRun os base t' u server)
    (h : Phase base s u 411 (reference (input (pointers base s) (count s) s.mem.read))) (result : u.regs.rax = s.regs.rdi+96) :
    ∃ out, RunTo os base s out ⟨front,client,server,popLog base s.regs.rsp⟩ := by
  have sp : u.regs.rsp = s.regs.rsp-392 := by rw [h.sp];unfold spot bottom atByte;bv_omega
  obtain ⟨out,path,mem,stack,pc,live,regs,cursor,df⟩ := restorePath e ⟨h.pc,h.live,sp,h.stable⟩
  refine ⟨out,t,t',u,first,left,right,path,rfl,live,pc,stack,cursor.trans result,regs,df.trans h.df,?_⟩
  rw [mem]
  exact h.progress

theorem RunTo.run {log} (h : RunTo os base s t log) : Run os base s log := by
  obtain ⟨a,b,c,first,left,right,path,len,live,pc,sp,cursor,regs,_,post⟩ := h
  exact ⟨a,b,c,t,first,left,right,path,len,live,pc,sp,cursor,regs,post⟩

theorem pairTo (os : OS) (base : Val) :
    ∀ s t, Entry os base s ∧ Grants os base s →
      Entry os base t ∧ Grants os base t → Public s t →
      ∃ trace, (∃ u, RunTo os base s u trace) ∧ (∃ v, RunTo os base t v trace) := by
  intro s t es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,j⟩ := et
  obtain ⟨front,a,b,left,right,ha,hb⟩ :=
    frontEqual e f g.copy j.copy g.extract j.extract pub
  obtain ⟨client,c,d,l1,r1,hc,hd⟩ := clientPair e f g j pub ha hb
  obtain ⟨server,v,w,l2,r2,hv,hw,x,y⟩ := serverPair e f g j pub hc hd
  have first := completeTo e left l1 l2 hv x
  have second := completeTo f right r1 r2 hw y
  rw [pub.1] at first
  exact ⟨_,first,second⟩

#print axioms pairTo
end Quic.InitialDerive.X86_64
