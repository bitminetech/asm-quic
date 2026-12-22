import Proofs.QuicOnFinARM64Clear
import Expected.QuicOnFinARM64Outcome
namespace Quic.OnFin.ARM64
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


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

def trace (base : Address) (s : State) (mac : Quic.FinishedMac.ARM64.Trace) : Trace :=
  .verify (front base s) mac
    (repairLog base (tls s+616) ++ copyLog base (work s) (reg s 0) 32 ++ prepareLog base (work s))
    (equalLog base (work s)) (endLog base (work s) ++ finishLog base s)

theorem complete (e : Entry os base s) (r : Supply os base delta s)
    (ok : Quic.OnFin.length (pointers base s) = 32)
    (path : Path base s (front base s) t) (h : Launch base s t) {mac}
    (run : Quic.FinishedMac.ARM64.RunTo os (macPC base) delta t u mac) :
    Run os base delta s (trace base s mac) := by
  obtain ⟨v,p1,h1⟩ := repair e (returned h e run)
  obtain ⟨w,p2,h2⟩ := copyWire e h1 ok 32 (by decide)
  obtain ⟨x,p3,h3⟩ := prepare e h2 ok
  obtain ⟨y,comparison,n,h4⟩ := compareRun e r h3
  obtain ⟨ret,p4,post⟩ := exitPath e h4
  refine ⟨ok,t,u,x,y,ret,path,rfl,(h.entry e r).1,run,(p1.trans p2).trans p3,?_,
    h3.entry e r,comparison,n,p4,rfl,post⟩
  rw [List.length_append,List.length_append,copyLength]
  rfl

theorem equal (os : OS) (base delta : Address) : EqualAt os base delta := by
  rintro s t ⟨e,r⟩ ⟨f,q⟩ p
  have len : Quic.OnFin.length (pointers base s) = Quic.OnFin.length (pointers base t) := by
    simp only [Quic.OnFin.length,pointers,p.2.1,p.2.2.1]
  by_cases ok : Quic.OnFin.length (pointers base s) = 32
  · have ok' := len.symm.trans ok
    obtain ⟨a,pa,ha⟩ := launch e ok
    obtain ⟨b,pb,hb⟩ := launch f ok'
    obtain ⟨mac,x,y,left,right⟩ := Quic.FinishedMac.ARM64.paired os (macPC base) delta
      a b (ha.entry e r) (hb.entry f q) (ha.visible hb e f p)
    refine ⟨trace base s mac,complete e r ok pa ha left,?_⟩
    have same : trace base s mac = trace base t mac := by
      simp only [trace,front,work,finishLog,stack,p.1,p.2.1,p.2.2.2.1]
    rw [same]
    exact complete f q ok' pb hb right
  · have bad : Quic.OnFin.length (pointers base t) ≠ 32 := by rwa [← len]
    refine ⟨.reject (rejectLog base s),⟨ok,rfl,reject e ok⟩,?_⟩
    have same : rejectLog base s = rejectLog base t := by simp only [rejectLog,finishLog,stack,p.1]
    rw [same]
    exact ⟨bad,rfl,reject f bad⟩

#print axioms equal
end Quic.OnFin.ARM64
