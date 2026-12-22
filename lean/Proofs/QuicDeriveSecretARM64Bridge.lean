import Proofs.QuicExpandLabelARM64Equal
import Expected.QuicDeriveSecretARM64Invoke
import Expected.QuicExpandLabelARM64Outcome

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

open Quic.HkdfExtract.ARM64 (Run)

open Crypto.ARM64.Imported (InstructionObservation)

def Returned (os : OS) (base : Address) (s : State) (trace : Trace) (out : State) :=
  RunTo os base s out trace ∧ Stable s out.mem

theorem endedStable (e : Entry os base s) (h : Linked os base s t)
    (eff : Effect (bottom s) t u (parameters s)) (rights : Retained t.mem u.mem) :
    ∃ out, Outer (win os) base u (endLog base s) out ∧ Exit s out ∧ Stable s out.mem := by
  obtain ⟨v,run,site,last,post⟩ := outputPath e h eff rights
  have p := one (s:=v) (k:=134) (site.fixed.code e) (by decide) site.pc site.live (dec134 (win os)) (op134_eq _ _)
  have frame : Written base s (op134 v) := by
    refine ⟨?_,site.live,?_,site.fixed⟩
    · change v.pc+4 = _
      rw [site.pc,atByte,BitVec.add_assoc];rfl
    · change v.sp+464 = _
      rw [site.sp]
      unfold work stack
      bv_omega
  obtain ⟨out,restore,mem,sp,link,live,status,saved⟩ := restorePath e frame
  change out.mem = v.mem at mem
  refine ⟨out,run.trans (.cons (.body (p.trans restore)) (.done _)),⟨sp,link,live,status.trans last,saved,?_⟩,?_⟩
  · rw [mem];exact post
  · rw [mem];exact site.fixed

theorem completeTo {xs : List InstructionObservation} (e : Entry os base s)
    (before : Outer (win os) base s (startLog base s) t) (h : Linked os base s t)
    (run : Run (hmacPC (win os) base) t xs u) (bound : xs.length ≤ 48294)
    (eff : Effect (bottom s) t u (parameters s)) :
    ∃ out, Returned os base s (transcript base s xs) out := by
  obtain ⟨out,after,post,stable⟩ := endedStable e h eff (retained run)
  exact ⟨out,⟨t,u,before,run,after,post,startBound e,bound,endBound e⟩,stable⟩

theorem pairTo (os : OS) (base : Address) :
    ∀ s t, Entry os base s → Entry os base t → Public s t →
      ∃ trace a b, Returned os base s trace a ∧ Returned os base t trace b := by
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
  obtain ⟨out,aRun⟩ := completeTo e head h left bound one
  obtain ⟨last,bRun⟩ := completeTo f other r right bound two
  have eq : transcript base s xs = transcript base t xs := by
    unfold transcript
    rw [(logs base pub).1,(logs base pub).2]
  exact ⟨_,out,last,aRun,eq.symm ▸ bRun⟩

#print axioms pairTo
end Quic.ExpandLabel.ARM64
