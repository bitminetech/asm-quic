import Proofs.QuicFramesOutCopyFacts
import Proofs.QuicFramesOutARM64CopyUnique
import Proofs.QuicCopyARM64Baseline
import Proofs.QuicFramesOutARM64CopyAdmit
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


structure CopyDone (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) (s t : Arm64.State) : Prop where
  witness : copyWitness a s t (copyEvents a q n)
  bound : (copyEvents a q n).length ≤ 7 * (sendCount a.b q) + 9
  memory : Copy.Copied s.mem.read8 t.mem.read8 (payload a q n).dst (payload a q n).src (payload a q n).count
  live : t.status = .Running
  frame : Quic.Copy.ARM64.Frame s t

theorem AtCopy.execute (k : AtCopy a q n s) (e : Loaded l a) (image : CopyImage a) :
    ∃ t, CopyDone a q n s t := by
  let l := copyLoad os (a.calls (copySite os.profile))
  let model := Quic.Copy.ARM64.registered (copyOS os)
  have checked : Equal (Copy.Registered.requirements model) :=
    by
      cases os
      · exact Quic.Copy.ARM64.linux_equal
      · exact Quic.Copy.ARM64.windows_equal
      · exact Quic.Copy.ARM64.macos_equal
  have entry : l.actualEntry = (a.b.child .copy) := by cases os <;> exact copyTarget e.located
  have ret : Copy.Registered.continuation l = continuation (a.calls (copySite os.profile)) := by cases os <;> rfl
  have len : (payload a q n).count = (sendCount a.b q) := rfl
  have sz : Copy.Registered.imageSize (copyOS os).profile = Copy.Registered.imageSize os.profile := by
    cases os <;> rfl
  obtain ⟨ready,key⟩ := k.granted e image
  have pub : model.key l s = payload a q n := key
  obtain ⟨t,run,mem,abi,frame,bound,pcs⟩ := copyFacts checked (l := l) (s := s) ready
  rw [pub] at run mem bound pcs
  rw [sz] at pcs
  have exec : Quic.Copy.ARM64.Executes l.actualEntry
      (Quic.Copy.ARM64.expectedTrace l.actualEntry (Quic.Copy.ARM64.getDst s)
        (Quic.Copy.ARM64.getSrc s) (Quic.Copy.ARM64.getCount s)
        (s.mem.read64 (Quic.Copy.ARM64.getCount s)).toNat) s t := run.2
  have eq : payload a q n = Quic.Copy.ARM64.key (os := copyOS os) l s := key.symm
  let raw := Quic.Copy.ARM64.expectedTrace (payload a q n).entry (payload a q n).dst
    (payload a q n).src (payload a q n).countPointer (payload a q n).count
  have rawExec : Quic.Copy.ARM64.Executes (a.b.child .copy) raw s t := by
    unfold raw
    rw [eq,← entry]
    exact exec
  have early := copyEarly raw Quic.Copy.ARM64.registeredAccess e.geometry e.bound image.apart pcs
  refine ⟨t,⟨⟨raw,⟨rawExec,early,abi.1.trans ret⟩,rfl,ready,run⟩,?_,mem,abi.2,frame⟩⟩
  change (copyEvents a q n).length ≤ 5 * (payload a q n).count + 6 at bound
  rw [len] at bound
  omega

theorem AtCopy.run (k : AtCopy a q n s) (e : Loaded l a) (image : CopyImage a)
    (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest)
      [.nested .copy (.inl (copyEvents a q n))] s t ∧ CopyDone a q n s t := by
  obtain ⟨t,done⟩ := k.execute e image
  have replay : copyRun a s t := by
    obtain ⟨raw,exec,_⟩ := done.witness
    exact ⟨raw,exec⟩
  exact ⟨t,.call .copy (copyPresent _) (congrArg some k.pc) replay done.witness
    (fun _ other => copyUnique replay other),done⟩

end Quic.FramesOut.ARM64
