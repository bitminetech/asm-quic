import Proofs.QuicExpandLabelARM64Return

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

open Crypto.ARM64.Imported (InstructionObservation)
open Quic.HkdfExtract.ARM64 (Run)

theorem startBound (e : Entry os base s) : steps (startLog base s) ≤ 263 := by
  have one := routeBound base s (reg s 1) (spot s 921) 42 (n:=labelLen s) (by have := e.labels;omega)
  have two := routeBound base s (reg s 3) (spot s (922+labelLen s)) 67 (n:=ctxLen s)
    (by have := e.contexts;omega)
  simp [steps] at one two
  simp [steps,startLog,contextLog,labelLog,Segment.steps,markLog,initLog,prefixLog,secretLog,formatLog,prepareLog]
  omega

theorem endBound (e : Entry os base s) : steps (endLog base s) ≤ 110 := by
  have out := routeBound base s (spot s 1232) (reg s 6) 112 (n:=(reg s 5).toNat) e.buffers.length
  simp [steps] at out
  simp [steps,endLog,outLog,Segment.steps,restoreLog]
  omega

theorem logs (base : Address) (pub : Public s t) :
    startLog base s = startLog base t ∧ endLog base s = endLog base t := by
  have r0 : reg s 0 = reg t 0 := congrArg Args.secret pub.2.1
  have r1 : reg s 1 = reg t 1 := congrArg Args.label pub.2.1
  have r2 : reg s 2 = reg t 2 := congrArg Args.labelLen pub.2.1
  have r3 : reg s 3 = reg t 3 := congrArg Args.context pub.2.1
  have r4 : reg s 4 = reg t 4 := congrArg Args.contextLen pub.2.1
  have r5 : reg s 5 = reg t 5 := congrArg Args.length pub.2.1
  have r6 : reg s 6 = reg t 6 := congrArg Args.dst pub.2.1
  simp only [startLog,endLog,outLog,contextLog,labelLog,markLog,initLog,secretLog,formatLog,
    prepareLog,routeLog,alignedLog,copyLog,stack,work,spot,bottom,labelLen,ctxLen,
    r0,r1,r2,r3,r4,r5,r6,pub.1]
  exact ⟨trivial,trivial⟩

def transcript (base : Address) (s : State) (xs : List InstructionObservation) : Trace :=
  ⟨startLog base s,xs,endLog base s⟩

theorem complete {xs : List InstructionObservation} (e : Entry os base s)
    (before : Outer (win os) base s (startLog base s) t) (h : Linked os base s t)
    (run : Run (hmacPC (win os) base) t xs u) (bound : xs.length ≤ 48294)
    (eff : Effect (bottom s) t u (parameters s)) :
    Executes os base s (transcript base s xs) := by
  obtain ⟨out,after,post⟩ := ended e h eff (retained run)
  exact ⟨t,u,out,before,run,after,post,startBound e,bound,endBound e⟩

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  intro s t e f pub
  obtain ⟨a,head,h⟩ := startPath e
  obtain ⟨b,other,r⟩ := startPath f
  have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
  have same : SameSize (parameters s) (parameters t) := by
    unfold parameters
    rw [pub.2.1];exact equal_size _ _ _
  have second := r.prep
  rw [low] at second
  obtain ⟨u,v,xs,left,right,bound,one,two⟩ := child h.prep second same (h.link.trans r.link.symm)
  rw [← low] at two
  have aRun := complete e head h left bound one
  have bRun := complete f other r right bound two
  have eq : transcript base s xs = transcript base t xs := by
    unfold transcript
    rw [(logs base pub).1,(logs base pub).2]
  exact ⟨_,aRun,eq.symm ▸ bRun⟩

#print axioms equal
end Quic.ExpandLabel.ARM64
