import Proofs.QuicInitialDeriveARM64Equal
import Expected.QuicInitialKeysARM64Child
namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


variable {s' t' : State} {done' : List UInt8}


theorem completeTo (e : Entry os base s) {front : Front} {client server : SideLog}
    (first : Start os base s front t)
    (left : SideRun os base t t' client) (right : SideRun os base t' u server)
    (h : Phase base s u 428 (reference (input (pointers base s) (count s) s.mem.read8))) (result : reg u 0 = reg s 0+96) :
    ∃ out, RunTo os base s out ⟨front,client,server,endLog base s⟩ := by
  have pc : u.pc = base+428 := h.pc
  have step := one (s:=u) (k:=107) (h.stable.code e) (by decide) pc h.live (dec107 (win os)) (op107_eq _ u)
  have exit : (op107 u).pc = base+432 := by change u.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have sp : (op107 u).sp = stack s := by
    change u.sp+288 = _
    rw [h.sp];unfold work stack;bv_omega
  obtain ⟨out,path,mem,stackEq,retPc,live,cursor,regs⟩ :=
    restorePath (t:=op107 u) e ⟨exit,h.live,sp,h.stable⟩
  refine ⟨out,t,t',u,first,left,right,step.trans path,rfl,live,retPc,stackEq,cursor.trans result,regs,?_⟩
  rw [mem]
  exact ⟨h.stable.keep,h.progress⟩

theorem RunTo.run {log} (h : RunTo os base s t log) : Run os base s log := by
  obtain ⟨a,b,c,first,left,right,path,len,live,pc,sp,cursor,regs,_,post⟩ := h
  exact ⟨a,b,c,t,first,left,right,path,len,live,pc,sp,cursor,regs,post⟩

theorem pairTo (os : OS) (base : Address) :
    ∀ s t, Entry os base s ∧ Grants os base s →
      Entry os base t ∧ Grants os base t → Public s t →
      ∃ trace, (∃ u, RunTo os base s u trace) ∧ (∃ v, RunTo os base t v trace) := by
  intro s t es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,j⟩ := et
  obtain ⟨front,a,b,left,right,ha,hb⟩ :=
    frontEqual e f g.extract j.extract pub
  obtain ⟨client,c,d,l1,r1,hc,hd⟩ := clientPair e f g j pub ha hb
  obtain ⟨server,v,w,l2,r2,hv,hw,x,y⟩ := serverPair e f g j pub hc hd
  have first := completeTo e left l1 l2 hv x
  have second := completeTo f right r1 r2 hw y
  unfold endLog stack at first second
  rw [pub.1] at first
  exact ⟨_,first,second⟩

#print axioms pairTo
end Quic.InitialDerive.ARM64
