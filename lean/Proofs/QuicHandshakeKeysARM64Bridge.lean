import Expected.QuicHandshakeKeysARM64Invoke
import Proofs.QuicHkdfExtractARM64Equal
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key EntryCode)
open Crypto.HKDFSHA256.ARM64 (extract extractProgram events)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)


theorem endedStable (e : Entry os base s) (h : Linked os base s t)
    (eff : ChildEffect (bottom s) (reg s 2) t u (saltArg s) (ikmArg s))
    (rights : Retained t.mem u.mem) :
    ∃ out, Path (win os) base u (popLog base s) out ∧ Exit s out ∧ Stable s out.mem := by
  have stable := preserve e h eff rights
  have pc := eff.pc.trans h.link
  have p := one (s:=u) (k:=97) (stable.code e) (by decide) pc eff.live (dec97 (win os)) (op97_eq _ _)
  have frame : Written base s (op97 u) := by
    refine ⟨?_,eff.live,?_,stable⟩
    · change u.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change u.sp+272 = _
      rw [eff.sp]
      change spot s 816 + 272 = _
      rw [← workSpot]
      unfold work stack
      bv_omega
  obtain ⟨out,restore,mem,sp,link,live,status,saved⟩ := restorePath e frame
  change out.mem = u.mem at mem
  refine ⟨out,p.trans restore,⟨sp,link,live,status.trans eff.status,saved,?_⟩,by rw [mem];exact stable⟩
  rw [mem]
  refine ⟨eff.result,?_⟩
  intro a away dst
  have off := e.off.mpr away
  have eq := stable.clearRead e (show free s a from ⟨off,dst⟩)
  simp only [Memory.read8,eq]

theorem completeStable (e : Entry os base s) (before : Outer (win os) base s (startLog base s) t)
    (h : Linked os base s t) :
    ∃ xs, Inner (hmacPC (win os) base) t (saltArg s) (ikmArg s) xs ∧
      ∃ out, RunTo os base s out (transcript os base s t xs) ∧ Stable s out.mem := by
  obtain ⟨u,xs,body,_,log,bound,eff⟩ := child h.prep
  obtain ⟨out,after,post,stable⟩ := endedStable e h eff body.keeps
  exact ⟨xs,log,out,⟨t,u,before,body,after,post,startBound base s,bound,rfl⟩,stable⟩

theorem pairTo (os : OS) (base : Address) :
    ∀ s t, Entry os base s → Entry os base t → Public s t →
      ∃ trace a b, (RunTo os base s a trace ∧ Stable s a.mem) ∧
        (RunTo os base t b trace ∧ Stable t b.mem) := by
  intro s t e f pub
  obtain ⟨a,head,h⟩ := stage e
  obtain ⟨b,other,r⟩ := stage f
  obtain ⟨xs,l,v,left⟩ := completeStable e head h
  obtain ⟨ys,u,w,right⟩ := completeStable f other r
  have together : transcript os base s a xs = transcript os base t b ys := by
    have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
    have dst : reg t 2 = reg s 2 := (congrArg Inputs.dst pub.2.1).symm
    have second := r.prep
    rw [low,dst] at second
    have eq := public_log h.prep second (h.link.trans r.link.symm) l u
    unfold transcript popLog stack
    rw [sameStart base pub,eq,pub.1]
  exact ⟨_,v,w,left,together.symm ▸ right⟩

#print axioms pairTo
end Quic.HkdfExtract.ARM64
