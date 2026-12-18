import Proofs.QuicOnStreamWriteARM64CopyGrant
import Proofs.QuicOnStreamWriteCopyFacts

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def copyEvents (a : Invocation os) := Quic.Copy.ARM64.traceAt (payload a)

structure CopyDone (a : Invocation os) (s t : State) : Prop where
  witness : copyWitness a s t (copyEvents a)
  bound : (copyEvents a).length ≤ 7 * a.x.count + 9
  memory : Copy.Copied s.mem.read8 t.mem.read8 (payload a).dst (payload a).src (payload a).count
  live : t.status = .Running
  frame : Quic.Copy.ARM64.Frame s t

theorem copy_exec (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) : ∃ t, CopyDone a s t := by
  let l := copyLoad os a.calls.copy
  let model := Quic.Copy.ARM64.registered (copyOS os)
  have checked : Equal (Copy.Registered.requirements model) :=
    (coverage_checked os).2.2.1
  have entry : l.actualEntry = a.b.copy := by cases os <;> exact e.located.copy.symm
  have ret : Copy.Registered.continuation l = continuation a.calls.copy := by cases os <;> rfl
  have len : (payload a).count = a.x.count := by simp only [payload,Buffers.copyBuffers]
  have sz : Copy.Registered.imageSize (copyOS os).profile = Copy.Registered.imageSize os.profile := by
    cases os <;> rfl
  obtain ⟨ready,key⟩ := copy_entry e k room more
  have pub : model.key l s = payload a := key
  obtain ⟨t,run,mem,abi,frame,bound,pcs⟩ := copy_facts checked (l := l) (s := s) ready
  rw [pub] at run mem bound pcs
  rw [sz] at pcs
  have exec : Quic.Copy.ARM64.Executes l.actualEntry
      (Quic.Copy.ARM64.expectedTrace l.actualEntry (Quic.Copy.ARM64.getDst s)
        (Quic.Copy.ARM64.getSrc s) (Quic.Copy.ARM64.getCount s)
        (s.mem.read64 (Quic.Copy.ARM64.getCount s)).toNat) s t := run.2
  have eq : payload a = Quic.Copy.ARM64.key (os := copyOS os) l s := key.symm
  let raw := Quic.Copy.ARM64.expectedTrace (payload a).entry (payload a).dst
    (payload a).src (payload a).countPointer (payload a).count
  have rawExec : Quic.Copy.ARM64.Executes a.b.copy raw s t := by
    unfold raw
    rw [eq,← entry]
    exact exec
  have early := copy_early raw Quic.Copy.ARM64.registeredAccess e.geometry pcs _ (copy_ret e)
  refine ⟨t,⟨⟨raw,⟨rawExec,early,abi.1.trans ret⟩,rfl,ready,run⟩,?_,mem,abi.2,frame⟩⟩
  change (copyEvents a).length ≤ 5 * (payload a).count + 6 at bound
  rw [len] at bound
  omega

end Quic.OnStreamWrite.ARM64
