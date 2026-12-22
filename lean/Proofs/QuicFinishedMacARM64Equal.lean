import Proofs.QuicFinishedMacARM64Finish

namespace Quic.FinishedMac.ARM64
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

open Crypto.ARM64.Imported (InstructionObservation)
open Quic.MessageHash.ARM64 (RunTo toOutput)

def trace (base : Address) (s : State) (expand : Quic.ExpandLabel.ARM64.Trace)
    (before : List Observation) (sha : List InstructionObservation) (after : List Observation)
    (mac : List InstructionObservation) : Trace :=
  ⟨front base s,expand,hashLog base,before,sha,after,transferLog base s,copyLog base s (tls s+616) 1488,
    packingLog base s,mac,popLog base s⟩

theorem copyLength (base : Address) (s : State) :
    (copyLog base s (tls s+616) 1488).length = 30 := by
  simp [copyLog,Quic.Copy.ARM64.expectedTrace,Quic.Copy.ARM64.loopTrace,
    Quic.Copy.ARM64.chunkWidth,Quic.Copy.ARM64.coreTrace]

theorem compose (e : Entry os base s) (r : Supply os base delta s) {a b c d f g t : State}
    {expand pre sha after}
    (initial : Path (win os) base s (front base s) a) (ha : Launch base s a)
    (run : Quic.ExpandLabel.ARM64.Returned os (expandPC base) a expand b)
    (setup : Path (win os) base b (hashLog base) c) (hc : ForHash base s c)
    (hash : RunTo (hashPC base) delta c d pre sha after)
    (transfer : Path (win os) base d (transferLog base s) f)
    (copy : Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s (tls s+616) 1488) f g)
    (pack : Path (win os) base g (packingLog base s) t) (h : Started os base s t) :
    ∃ mac, Run os base delta s (trace base s expand pre sha after mac) ∧
      Direct.Inner (hmacPC (win os) base) t (salt s t) (macMessage s t) mac := by
  obtain ⟨u,mac,child,_,inner,len,effect⟩ := Direct.child h.call
  obtain ⟨v,last,out⟩ := h.finish e effect child.keeps
  exact ⟨mac,⟨a,b,c,d,f,g,t,u,v,initial,rfl,ha.entry e r,run.1,setup,rfl,
    hc.entry r,hc.length e,hash,transfer,rfl,copy,copyLength _ _,pack,rfl,child,len,last,rfl,out⟩,inner⟩

theorem visibleTrace (p : Public s t) (expand pre sha post mac) :
    trace base s expand pre sha post mac = trace base t expand pre sha post mac := by
  simp only [trace,front,initLog,transferLog,checkLog,storeLog,copyLog,packingLog,reloadLog,popLog,
    spot,bottom,work,stack,p.1,p.2.2.2.1]

theorem equal (os : OS) (base delta : Address) : EqualAt os base delta := by
  rintro s t ⟨e,r⟩ ⟨f,q⟩ p
  obtain ⟨a,first,ha⟩ := launch e
  obtain ⟨a',first',ha'⟩ := launch f
  obtain ⟨expand,b,b',run,run'⟩ := Quic.ExpandLabel.ARM64.pairTo os (expandPC base) _ _
    (ha.entry e r) (ha'.entry f q) (ha.visible ha' p)
  obtain ⟨c,setup,hc⟩ := (ha.done e r run).start e
  obtain ⟨c',setup',hc'⟩ := (ha'.done f q run').start f
  obtain ⟨pre,sha,post,left,right⟩ := Native.equal (hashPC base) delta _ _
    (hc.entry r) (hc'.entry q) (hc.visible hc' e f p)
  obtain ⟨d,hash⟩ := toOutput left
  obtain ⟨d',hash'⟩ := toOutput right
  obtain ⟨x,y,z,transfer,copy,pack,h⟩ := tailRun e r (hc.resume e hash)
  obtain ⟨x',y',z',transfer',copy',pack',h'⟩ := tailRun f q (hc'.resume f hash')
  obtain ⟨mac,l,inner⟩ := compose e r first ha run setup hc hash transfer copy pack h
  obtain ⟨mac',l',inner'⟩ := compose f q first' ha' run' setup' hc' hash' transfer' copy' pack' h'
  have same : mac = mac' := by
    have g := h.call
    have addr : macLow s = macLow t := by rw [macLow,macLow,spot,spot,bottom,bottom,p.1]
    rw [addr,p.2.2.1] at g
    exact Direct.public_log g h'.call (h.link.trans h'.link.symm) inner inner'
  refine ⟨_,l,?_⟩
  rw [visibleTrace p,same]
  exact l'

#print axioms equal

end Quic.FinishedMac.ARM64
