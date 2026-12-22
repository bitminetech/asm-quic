import Proofs.QuicFinishedMacARM64Equal
import Expected.QuicFinMessageARM64Invoke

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

theorem Started.finishFramed (h : Started os base s t) (e : Entry os base s)
    (eff : Direct.ChildEffect (macLow s) (reg s 1) t u (salt s t) (macMessage s t))
    (rights : Retained t.mem u.mem) :
    ∃ out, Path (win os) base u (popLog base s) out ∧ Exit base s out ∧
      Retained s.mem out.mem ∧ (∀ p, free s p → out.mem.cells p = s.mem.cells p) := by
  have same (p : Address) (away : ¬ within (bottom s) 1680 p) (dst : ¬within (reg s 1) 32 p) :
      u.mem.cells p = t.mem.cells p := by
    apply eff.frame p _ _ dst
    · rw [within,macLow,spot,e.stack.index (by decide)]
      unfold within at away;omega
    · rw [macLow,spot,plus,within,e.stack.index (by decide)]
      unfold within at away;omega
  have stable : Stable s u.mem := by
    refine ⟨h.data.stable.keep.trans rights,?_⟩
    intro p hp
    refine Eq.trans (same p ?_ ?_) (h.data.stable.frame p hp)
    · rw [within,e.low]
      have := e.room
      rcases hp with f | spill
      · have := f.1
        unfold stackFree at this;omega
      · omega
    · rcases hp with f | spill
      · exact f.2.2
      · intro dst
        apply e.buffers.dst.apart p dst
        rw [within,e.low]
        have := e.room;omega
  have pc := eff.pc.trans h.link
  have p := one (s:=u) (k:=69) (stable.code e) (by decide) pc eff.live (dec69 (win os)) (op69_eq _ _)
  have frame : Written base s (op69 u) := by
    refine ⟨?_,eff.live,?_,stable⟩
    · change u.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change u.sp+272 = _
      rw [eff.sp,macLow,spot,plus]
      change spot s 1408 + 272 = _
      rw [← workSpot]
      unfold work stack
      bv_omega
  obtain ⟨out,restore,mem,sp,link,live,status,saved⟩ := restorePath e frame
  change out.mem = u.mem at mem
  refine ⟨out,p.trans restore,⟨sp,link,live,status.trans eff.status,saved,?_⟩,
    by rw [mem];exact stable.keep,fun p hp => by rw [mem];exact stable.clearRead e hp⟩
  rw [mem]
  refine commit e.buffers h.data.result eff.result ?_
  intro a away dst
  have small : ¬within (bottom s) 1680 a := by unfold within at away ⊢;omega
  simp only [Memory.read8,same a small dst]

theorem framed (e : Entry os base s) (r : Supply os base delta s) {a b c d f g t : State}
    {expand pre sha after}
    (initial : Path (win os) base s (front base s) a) (ha : Launch base s a)
    (run : Quic.ExpandLabel.ARM64.Returned os (expandPC base) a expand b)
    (setup : Path (win os) base b (hashLog base) c) (hc : ForHash base s c)
    (hash : Quic.MessageHash.ARM64.RunTo (hashPC base) delta c d pre sha after)
    (transfer : Path (win os) base d (transferLog base s) f)
    (copy : Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s (tls s+616) 1488) f g)
    (pack : Path (win os) base g (packingLog base s) t) (h : Started os base s t) :
    ∃ mac v, Quic.FinishedMac.ARM64.RunTo os base delta s v (trace base s expand pre sha after mac) ∧
      Direct.Inner (hmacPC (win os) base) t (salt s t) (macMessage s t) mac := by
  obtain ⟨u,mac,child,_,inner,len,effect⟩ := Direct.child h.call
  obtain ⟨v,last,out⟩ := h.finishFramed e effect child.keeps
  exact ⟨mac,v,⟨a,b,c,d,f,g,t,u,initial,rfl,ha.entry e r,run.1,setup,rfl,
    hc.entry r,hc.length e,hash,transfer,rfl,copy,copyLength _ _,pack,rfl,child,len,last,rfl,out⟩,inner⟩

theorem paired (os : OS) (base delta : Address) :
    ∀ s t, Entry os base s ∧ Supply os base delta s → Entry os base t ∧ Supply os base delta t →
    Public s t → ∃ log a b, Quic.FinishedMac.ARM64.RunTo os base delta s a log ∧
      Quic.FinishedMac.ARM64.RunTo os base delta t b log := by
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
  obtain ⟨mac,v,l,inner⟩ := framed e r first ha run setup hc hash transfer copy pack h
  obtain ⟨mac',w,l',inner'⟩ := framed f q first' ha' run' setup' hc' hash' transfer' copy' pack' h'
  have same : mac = mac' := by
    have g := h.call
    have addr : macLow s = macLow t := by rw [macLow,macLow,spot,spot,bottom,bottom,p.1]
    rw [addr,p.2.2.1] at g
    exact Direct.public_log g h'.call (h.link.trans h'.link.symm) inner inner'
  refine ⟨_,v,w,l,?_⟩
  rw [visibleTrace p,same]
  exact l'

#print axioms paired

end Quic.FinishedMac.ARM64
