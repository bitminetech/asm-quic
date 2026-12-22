import Expected.QuicSendVNX86Log
import Proofs.QuicSendVNX86Finish
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}


open Quic.Copy.X86_64 (expectedTrace transfers)

theorem copyLength (base : Val) (s : Cpu) (src : Val) (k n : Nat) :
    (copyLog base s src k n).length = n+4 := by
  simp [copyLog,expectedTrace,transfers]

def tailLog (base : Val) (s : Cpu) : TailLog :=
  if alignedDest (data s) then
    .callCopy (beforeLog base s.regs.rsp s.regs.rdi (data s))
      (copyLog base s (data s).dcid (71+(data s).s) (data s).d)
      (afterLog base s.regs.rsp (data s))
  else .inlineCopy (directLog base s.regs.rsp s.regs.rdi (data s))

theorem ended (e : Entry os base s) (h : Drawn base s t) :
    Ended base s t (tailLog base s) := by
  have d := e.geometry.dBound
  have c := e.geometry.sBound
  unfold tailLog
  split
  · rename_i al
    obtain ⟨a,b,u,p,copy,q,out⟩ := indirect e h al
    refine ⟨u,out,a,b,p,?_,copy,?_,q,?_⟩
    · simp [beforeLog,firstLog,localLog,testLog,leadLog,sizeLog,repLog,saveLogAt];omega
    · rw [copyLength];omega
    · simp [afterLog,resumeLog,finalLog,endLog,popLog]
  · rename_i al
    obtain ⟨u,p,out⟩ := direct e h al
    refine ⟨u,out,p,?_⟩
    simp [directLog,firstLog,localLog,testLog,leadLog,sizeLog,repLog,finalLog,endLog,popLog];omega

def setupLog (base : Val) (s : Cpu) :=
  checkLog base ++ (socketLog base (s.regs.rsp-136) (pointers s) (data s) ++
    routeLog base (s.regs.rsp-136))

def addressLog (base : Val) (s : Cpu) := copyLog base s ((pointers s).event+24) 24 32

def randomLog (base : Val) (s : Cpu) :=
  resumeLog base (s.regs.rsp-136) 154 ++ drawLog base (s.regs.rsp-136) (data s).slot

def successLog (base : Val) (s : Cpu) (pre : List Event) (rounds : List Quic.Random.X86_64.Round)
    (post : List Event) : SuccessLog :=
  ⟨setupLog base s,addressLog base s,randomLog base s,pre,rounds,post,tailLog base s⟩

theorem sameSuccess (p : Public s t) (base : Val) (pre rounds post) :
    successLog base s pre rounds post = successLog base t pre rounds post := by
  have hdr : s.regs.rdi = t.regs.rdi := congrArg Pointers.header p.2.1
  simp only [successLog,setupLog,addressLog,randomLog,tailLog,copyLog,spillAddress,
    hdr,p.1,p.2.1,p.2.2.1]

def Approached (base : Val) (s u v : Cpu) :=
  ∃ a b, Path base u (setupLog base s) a ∧
    Quic.Copy.X86_64.Executes (copyPC base) (addressLog base s) a b ∧
    Path base b (randomLog base s) v ∧ Drawing base s v

theorem approach (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Quic.Action.Registered.Completed (keyAt base s) 1 t.mem.read u.mem.read)
    (fit : (keyAt base s).fits) :
    ∃ v, Approached base s u v := by
  obtain ⟨w,q,at83,amount⟩ := proceed e h r done fit
  obtain ⟨y,z,at105,ptr,save,sock⟩ := socket e at83 amount
  obtain ⟨a,b,c,f,copy,j,at174,slot,bytes⟩ := route e at105 ptr save sock
  obtain ⟨v,g,entry⟩ := draw e at174 slot bytes
  exact ⟨v,a,b,q.trans (z.trans f),copy,j.trans g,entry⟩

theorem Approached.drawing (h : Approached base s t u) : Drawing base s u := by
  obtain ⟨_,_,_,_,_,a⟩ := h
  exact a

theorem Approached.sent {v : Cpu} {pre rounds post}
    (h : Approached base s t u) (e : Entry os base s)
    (call : Quic.Random.X86_64.CallRun (win os) (randomPC base) u pre rounds post v)
    (out : Drawn base s v) : Sent os base s t (successLog base s pre rounds post) := by
  obtain ⟨a,b,p,q,r,entry⟩ := h
  refine ⟨a,b,u,v,p,?_,q,?_,r,?_,call,?_,ended e out⟩
  · simp [successLog,setupLog,checkLog,socketLog,routeLog,testLog,saveLogAt]
  · simp [successLog,addressLog,copyLength]
  · simp [successLog,randomLog,resumeLog,drawLog]
  · obtain ⟨_,_,_,_,_,len,_⟩ := call
    change rounds.length = 1
    rw [len,Quic.Random.X86_64.size,entry.count];rfl

#print axioms Approached.sent
end Quic.SendVN.X86_64
