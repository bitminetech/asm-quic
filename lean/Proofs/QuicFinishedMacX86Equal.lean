import Proofs.QuicFinishedMacX86Tail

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

theorem visibleTrace (p : Public s t) (expand pre sha post mac) :
    trace base s expand pre sha post mac = trace base t expand pre sha post mac := by
  simp only [trace,front,initLog,hashLog,transferLog,storeLog,copyLog,packingLog,reloadLog,macLog,
    spot,bottom,p.1,p.2.2.2.1]

theorem equal (os : OS) (link : LinkProfile) (base : Val) : EqualAt os link base := by
  rintro s t ⟨e,r⟩ ⟨f,q⟩ p
  obtain ⟨a,first,ha⟩ := launch e r.first
  obtain ⟨a',first',ha'⟩ := launch f q.first
  obtain ⟨expand,b,b',run,run'⟩ := Quic.DeriveSecret.X86_64.pair os (expandPC base) _ _
    (ha.entry e r.toResources) (ha'.entry f q.toResources) (ha.visible ha' p)
  obtain ⟨c,setup,hc⟩ := (ha.done e run).start e r.second
  obtain ⟨c',setup',hc'⟩ := (ha'.done f run').start f q.second
  obtain ⟨pre,sha,post,d,d',hash,hash'⟩ := Native.equal link (hashPC base) _ _
    (hc.entry e r.toResources) (hc'.entry f q.toResources) (hc.visible hc' e f p)
  obtain ⟨x,y,z,transfer,copy,pack,h⟩ := tailRun e r (hc.resume e hash)
  obtain ⟨x',y',z',transfer',copy',pack',h'⟩ := tailRun f q (hc'.resume f hash')
  have same : macEvents os base s z = macEvents os base t z' := by
    have g := h.direct e r
    have addr : low s = low t := by rw [low,low,spot,spot,bottom,bottom,p.1]
    rw [addr,p.2.2.1] at g
    exact Direct.public_log g (h'.direct f q)
  refine ⟨_,compose e r first ha run setup hc hash transfer copy pack h,?_⟩
  rw [visibleTrace p,same]
  exact compose f q first' ha' run' setup' hc' hash' transfer' copy' pack' h'

#print axioms equal

end Quic.FinishedMac.X86_64
