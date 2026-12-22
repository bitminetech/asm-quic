import Proofs.QuicOnFinX86Clear
import Proofs.QuicFinishedMacX86Equal
import Expected.QuicOnFinX86Outcome
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {link : LinkProfile}

def trace (base : Val) (s : Cpu) (mac : Quic.FinishedMac.X86_64.Trace) : Trace :=
  .verify (front base s) mac
    (repairLog base s.regs.rbp ++ copyLog base s.regs.rsp s.regs.rdi 32 ++ prepareLog base s.regs.rsp)
    (equalLog base s.regs.rsp)
    (resultLog base s.regs.rsp ++ wipeLog base s.regs.rsp 8 ++ endLog base s.regs.rsp)

theorem complete (e : Entry os base s) (r : Supply os link base s)
    (ok : length (pointers base s) = 32)
    (path : Path base s (front base s) t) (h : Launch base s t) {mac}
    (run : Quic.FinishedMac.X86_64.Run os link (macPC base) t mac) :
    Run os link base s (trace base s mac) := by
  obtain ⟨a,b,c,d,f,g,j,i,u,detail⟩ := run
  have childRun : Quic.FinishedMac.X86_64.RunTo os link (macPC base) t u mac :=
    ⟨a,b,c,d,f,g,j,i,detail⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,nv,df,out⟩ := detail
  obtain ⟨v,p1,h1⟩ := repair e (returned h e live pc sp nv df out)
  obtain ⟨w,p2,h2⟩ := copyWire e h1 ok 32 (by decide)
  obtain ⟨x,p3,h3⟩ := prepare e h2 ok
  obtain ⟨y,comparison,n,h4⟩ := compareRun e r h3
  obtain ⟨z,p4,h5⟩ := resultPath e h4
  obtain ⟨last,p5,h6⟩ := wipe e h5 (by decide)
  obtain ⟨ret,p6,post⟩ := exitPath e h6
  refine ⟨ok,t,u,x,y,ret,path,rfl,(h.entry e r).1,childRun,(p1.trans p2).trans p3,?_,
    h3.entry e r,comparison,n,(p4.trans p5).trans p6,rfl,post⟩
  rw [List.length_append,List.length_append,copyLength]
  rfl

theorem equal (os : OS) (link : LinkProfile) (base : Val) : EqualAt os link base := by
  rintro s t ⟨e,r⟩ ⟨f,q⟩ p
  have len : length (pointers base s) = length (pointers base t) := by
    simp only [length,pointers,p.2.1,p.2.2.1]
  by_cases ok : length (pointers base s) = 32
  · have ok' := len.symm.trans ok
    obtain ⟨a,pa,ha⟩ := start e ok
    obtain ⟨b,pb,hb⟩ := start f ok'
    obtain ⟨mac,left,right⟩ := Quic.FinishedMac.X86_64.equal os link (macPC base)
      a b (ha.entry e r) (hb.entry f q) (ha.visible hb e f p)
    refine ⟨trace base s mac,complete e r ok pa ha left,?_⟩
    have same : trace base s mac = trace base t mac := by
      simp only [trace,front,p.1,p.2.1,p.2.2.2.2.1]
    rw [same]
    exact complete f q ok' pb hb right
  · have bad : length (pointers base t) ≠ 32 := by rwa [← len]
    refine ⟨.reject (rejectLog base s.regs.rsp),⟨ok,rfl,reject e ok⟩,?_⟩
    rw [p.1]
    exact ⟨bad,rfl,reject f bad⟩

#print axioms equal
end Quic.OnFin.X86_64
