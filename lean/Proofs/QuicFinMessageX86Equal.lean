import Proofs.QuicFinMessageX86Child
import Proofs.QuicFinishedMacX86Equal
import Expected.QuicFinMessageX86Outcome
namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

def trace (base : Val) (s : Cpu) (mac : Quic.FinishedMac.X86_64.Trace) : Trace :=
  ⟨front base s,mac,⟨base+53,5,[]⟩ :: popLog base s.regs.rsp⟩

theorem complete (e : Entry os base s) (r : Supply os link base s)
    (path : Path base s (front base s) t) (h : Launch base s t) {mac}
    (run : Quic.FinishedMac.X86_64.Run os link (macPC base) t mac) :
    Run os link base s (trace base s mac) := by
  obtain ⟨a,b,c,d,f,g,j,i,u,detail⟩ := run
  have childRun : Quic.FinishedMac.X86_64.RunTo os link (macPC base) t u mac :=
    ⟨a,b,c,d,f,g,j,i,detail⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,nv,df,out⟩ := detail
  rw [h.low,h.args,h.length e] at out
  have post := finish e.buffers e.length (by decide) h.data out
  have stable : Stable s u.mem := by
    intro x hx
    obtain ⟨w,q,y⟩ := e.apart hx
    exact (out.frame x y q (fun z => w (e.buffers.member z))).trans (h.stable x hx)
  have pc53 : u.rip = base+53 := pc.trans h.link
  have first := single53 (s:=u) (stable.code e) pc53 live
  have back : Back base s (op53 u) := by
    refine ⟨?_,live,?_,stable⟩
    · change u.rip+5 = _
      rw [pc53,BitVec.add_assoc];rfl
    · change u.regs.rsp = _
      rw [sp,h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  obtain ⟨v,last,mem,sp',pc',live',nv',rax,df'⟩ := restorePath e back
  refine ⟨t,u,v,path,rfl,(h.entry e r).1,childRun,first.trans last,rfl,live',pc',sp',?_,nv',df'.trans df,?_⟩
  · have dst : u.regs.r12 = s.regs.rdi := (congrArg (fun z => z.2.2.1) nv).trans h.dst
    exact rax.trans (congrArg (· + 36) dst)
  · rw [mem]
    exact post

theorem equal (os : OS) (link : LinkProfile) (base : Val) : EqualAt os link base := by
  rintro s t ⟨e,r⟩ ⟨f,q⟩ p
  obtain ⟨a,pa,ha⟩ := start e
  obtain ⟨b,pb,hb⟩ := start f
  obtain ⟨mac,left,right⟩ := Quic.FinishedMac.X86_64.equal os link (macPC base)
    a b (ha.entry e r) (hb.entry f q) (ha.visible hb e f p)
  refine ⟨trace base s mac,complete e r pa ha left,?_⟩
  have same : trace base s mac = trace base t mac := by simp only [trace,front,p.1,p.2.1]
  rw [same]
  exact complete f q pb hb right

#print axioms equal

end Quic.FinMessage.X86_64
