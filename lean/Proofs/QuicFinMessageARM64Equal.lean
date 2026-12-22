import Proofs.QuicFinMessageARM64Child
import Expected.QuicFinMessageARM64Outcome
namespace Quic.FinMessage.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

def trace (base : Address) (s : State) (mac : Quic.FinishedMac.ARM64.Trace) : Trace :=
  ⟨front base s,mac,⟨base+68,4,[]⟩ :: restoreLog base (stack s)⟩

theorem complete (e : Entry os base s) (r : Supply os base delta s)
    (path : Path base s (front base s) t) (h : Launch base s t) {mac}
    (run : Quic.FinishedMac.ARM64.RunTo os (macPC base) delta t u mac) :
    Run os base delta s (trace base s mac) := by
  have ran := run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,exit,keep,same⟩ := ran
  obtain ⟨sp,pc,live,_,save,out⟩ := exit
  rw [h.low,h.args,h.length e] at out
  have data : Before (bottom s) 1888 (pointers base s) s.mem.read8 t.mem.read8 := by
    rw [h.mem]
    exact before e
  have post := finish e.buffers e.length (by decide) data out
  have stable : Stable s u.mem := by
    refine ⟨h.stable.keep.trans keep,?_⟩
    intro x hx
    obtain ⟨w,q,y⟩ := e.apart hx
    refine Eq.trans (same x ⟨?_,?_,?_⟩) (h.stable.frame x hx)
    · rw [Quic.FinishedMac.ARM64.stackFree,h.sp,stackNat e]
      rw [within,e.low] at y
      have := e.room;omega
    · change ¬within (reg t 20+616) 32 x
      rw [h.tlsPtr]
      exact q
    · change ¬within (reg t 1) 32 x
      rw [h.output]
      exact fun z => w (e.buffers.member z)
  have pc68 : u.pc = base+68 := pc.trans h.link
  have first := one (s:=u) (k:=17) (stable.code e) (by decide) pc68 live dec17 (op17_eq _ _)
  have frame : Written base s (op17 u) := by
    refine ⟨?_,live,sp.trans h.sp,stable⟩
    change u.pc+4 = _
    rw [pc68,BitVec.add_assoc];rfl
  obtain ⟨v,last,mem,sp',pc',live',cursor,saved⟩ := restorePath e frame
  have dst : reg u 21 = reg s 0 := (save 2).trans h.dst
  refine ⟨t,u,v,path,rfl,(h.entry e r).1,run,first.trans last,rfl,sp',pc',live',?_,saved,?_⟩
  · exact cursor.trans (congrArg (· + 36) dst)
  · rw [mem]
    exact post

theorem equal (os : OS) (base delta : Address) : EqualAt os base delta := by
  rintro s t ⟨e,r⟩ ⟨f,q⟩ p
  obtain ⟨a,pa,ha⟩ := launch e
  obtain ⟨b,pb,hb⟩ := launch f
  obtain ⟨mac,x,y,left,right⟩ := Quic.FinishedMac.ARM64.paired os (macPC base) delta
    a b (ha.entry e r) (hb.entry f q) (ha.visible hb e f p)
  refine ⟨trace base s mac,complete e r pa ha left,?_⟩
  have same : trace base s mac = trace base t mac := by simp only [trace,front,stack,p.1,p.2.1]
  rw [same]
  exact complete f q pb hb right

#print axioms equal


end Quic.FinMessage.ARM64
