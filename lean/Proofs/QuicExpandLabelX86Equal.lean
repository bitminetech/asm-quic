import Expected.QuicExpandLabelX86Outcome
import Proofs.QuicExpandLabelX86Safe

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

open Quic.HkdfExtract.X86_64 (Run)

theorem startBound (e : Entry os base s) : steps (startLog base s) ≤ 155 := by
  have one := bound163 base s s.regs.rsi (spot s 985) (labelLen s)
  have two := bound250 base s s.regs.rcx (spot s (986+labelLen s)) (ctxLen s)
  have l := e.labels
  have c := e.contexts
  simp [steps] at one two
  simp [steps,startLog,contextLog,labelLog,Segment.steps,markLog,initLog,saveLog,secretLog,formatLog,prepareLog]
  omega

theorem endBound (e : Entry os base s) : steps (endLog base s) ≤ 91 := by
  have out := bound442 base s (spot s 1296) s.regs.r10 s.regs.r9.toNat
  have n : s.regs.r9.toNat ≤ 64 := e.buffers.length
  simp [steps] at out
  simp [steps,endLog,outLog,Segment.steps,popLog]
  omega

theorem logs (base : Val) (pub : Public s t) :
    startLog base s = startLog base t ∧ endLog base s = endLog base t := by
  have r0 : s.regs.rdi = t.regs.rdi := congrArg Args.secret pub.2.1
  have r1 : s.regs.rsi = t.regs.rsi := congrArg Args.label pub.2.1
  have r2 : s.regs.rdx = t.regs.rdx := congrArg Args.labelLen pub.2.1
  have r3 : s.regs.rcx = t.regs.rcx := congrArg Args.context pub.2.1
  have r4 : s.regs.r8 = t.regs.r8 := congrArg Args.contextLen pub.2.1
  have r5 : s.regs.r9 = t.regs.r9 := congrArg Args.length pub.2.1
  have r6 : s.regs.r10 = t.regs.r10 := congrArg Args.dst pub.2.1
  simp only [startLog,endLog,outLog,contextLog,labelLog,markLog,initLog,secretLog,formatLog,
    prepareLog,selectLog163,selectLog250,selectLog442,wordsLog174,wordsLog261,wordsLog453,
    copyLog,spot,bottom,labelLen,ctxLen,r0,r1,r2,r3,r4,r5,r6,pub.1]
  exact ⟨trivial,trivial⟩

def transcript (base : Val) (s : Cpu) (xs : List Crypto.X86_64.Event) : Trace :=
  ⟨startLog base s,xs,endLog base s⟩

theorem complete {xs : List Crypto.X86_64.Event} (e : Entry os base s)
    (before : Outer base s (startLog base s) t) (h : Called os base s t)
    (run : Run (hmacPC (win os) base) (grants (hmacPC (win os) base) (bottom s)) t xs u)
    (bound : xs.length ≤ 95000) (eff : Effect (bottom s) t u (parameters s)) :
    Executes os base s (transcript base s xs) := by
  obtain ⟨out,after,post⟩ := ended e h eff
  exact ⟨t,u,out,before,run,after,post,startBound e,bound,endBound e,startSafe e,endSafe e⟩

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t e f pub
  obtain ⟨a,head,h⟩ := startPath e
  obtain ⟨b,other,r⟩ := startPath f
  have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
  have same : SameSize (parameters s) (parameters t) := by
    unfold parameters
    rw [pub.2.1];exact equal_size _ _ _
  have second := r.prepared
  rw [low] at second
  obtain ⟨u,v,xs,left,right,bound,one,two⟩ := child h.prepared second same (h.ret.trans r.ret.symm)
  rw [← low] at two right
  have aRun := complete e head h left bound one
  have bRun := complete f other r right bound two
  have eq : transcript base s xs = transcript base t xs := by
    unfold transcript
    rw [(logs base pub).1,(logs base pub).2]
  exact ⟨_,aRun,eq.symm ▸ bRun⟩

#print axioms equal
end Quic.ExpandLabel.X86_64
