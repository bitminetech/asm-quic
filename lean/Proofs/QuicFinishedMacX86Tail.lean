import Proofs.QuicFinishedMacX86Finish
import Expected.QuicFinishedMacX86Outcome

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

def transferLog (base : Val) (s : Cpu) := prepareLog base ++ alignLog base ++ storeLog base s
def packingLog (base : Val) (s : Cpu) := reloadLog base s ++ macLog base s

theorem tailRun (e : Entry os base s) (r : Supply os link base s) (h : Ready base s t 118) :
    ∃ x y z, Path base t (transferLog base s) x ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s) x y ∧
      Path base y (packingLog base s) z ∧ MacArgs base os s z := by
  obtain ⟨a,p,ha⟩ := prepare h e
  obtain ⟨b,q,hb⟩ := align ha e
  obtain ⟨x,f,hx⟩ := hb.push e r.third
  obtain ⟨y,c,hy⟩ := hx.run e r
  obtain ⟨d,g,hd⟩ := reload e hy
  obtain ⟨z,k,hz⟩ := hd.push e r.fourth
  exact ⟨x,y,z,(p.trans q).trans f,c,g.trans k,hz⟩

abbrev macEvents (os : OS) (base : Val) (s t : Cpu) :=
  Direct.log (hmacPC (win os) base) t (salt s t) (macMessage s t)

def trace (base : Val) (s : Cpu) (expand : Quic.ExpandLabel.X86_64.Trace)
    (before : List Observation) (sha : List Crypto.X86_64.Event) (after : List Observation)
    (mac : List Crypto.X86_64.Event) : Trace :=
  ⟨front base s,expand,hashLog base s,before,sha,after,transferLog base s,copyLog base s,
    packingLog base s,mac,popLog base s.regs.rsp⟩

theorem compose (e : Entry os base s) (r : Supply os link base s) {a b c d f g t : Cpu}
    {expand pre sha after}
    (initial : Path base s (front base s) a) (ha : Launch base s a)
    (run : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) a b expand)
    (setup : Path base b (hashLog base s) c) (hc : ForHash base s c)
    (hash : Native.Run link (hashPC base) c d pre sha after)
    (transfer : Path base d (transferLog base s) f)
    (copy : Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s) f g)
    (pack : Path base g (packingLog base s) t) (h : MacArgs base os s t) :
    Run os link base s (trace base s expand pre sha after (macEvents os base s t)) := by
  obtain ⟨u,child,len,effect⟩ := Direct.child (h.direct e r)
  obtain ⟨back,status,df,out⟩ := h.done e effect
  obtain ⟨v,last,mem,sp,pc,live,nv,rax,forward⟩ := restorePath e back
  refine ⟨a,b,c,d,f,g,t,u,v,initial,rfl,ha.entry e r.toResources,run,setup,rfl,
    hc.entry e r.toResources,hc.length e,hash,transfer,rfl,copy,rfl,pack,rfl,child,len,
    last,rfl,live,pc,sp,rax.trans status,nv,forward.trans df,?_⟩
  rw [mem]
  exact out

#print axioms compose

end Quic.FinishedMac.X86_64
