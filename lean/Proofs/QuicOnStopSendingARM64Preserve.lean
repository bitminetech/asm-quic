import Proofs.QuicOnStopSendingARM64System


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamDrop.ARM64 (FullSteps)
open Quic.StreamDrop.Registered (inScope)

theorem system (e : Loaded load a) (lease : DropLease a) {es : List Event}
    (run : FullSteps a.b.dropEntry (a.b.receiver os.profile).entry a.b.heapEntry es s t)
    (scope : ∀ ev ∈ es, inScope os.profile (a.b.drop os.profile) ev)
    (f : Framed a s) : (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
  have access {s : State} (f : Framed a s) : DropPlatform a s := by
    apply lease s _ (MemoryFrame.perm f)
    intro v live
    have h := e.geometry.codeProtected live
    exact MemoryFrame.outside f v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))
  have target : a.calls.receive.receiver.actualEntry = (a.b.receiver os.profile).entry :=
    (e.located.receive.targets e.located.drop e.link.drop.1).1
  induction run with
  | stop => rfl
  | @callee s u t i events pc actual rest ih =>
    have image := (access f).calleeImage
    rw [← e.located.heap] at image
    have fetch := Quic.HeapFree.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.HeapFree.ARM64.program a.b.heapEntry).evalInst
        (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have safe := heapStable a.b.heapEntry s i (localWrites e (scope _ List.mem_cons_self))
    rw [← got] at safe
    exact (ih (fun ev h => scope ev (List.mem_cons_of_mem _ h))
      (f.extend ⟨safe.1.outside,safe.1.perm,safe.1.readable⟩)).trans safe.2
  | @wrapper s u t i events pc actual rest ih =>
    have image := (access f).wrapperImage
    rw [← e.located.drop] at image
    have fetch := Quic.StreamDrop.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.StreamDrop.ARM64.program a.b.dropEntry).evalInst
        (Quic.StreamDrop.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have safe := releaseStable a.b.dropEntry s i (localWrites e (scope _ List.mem_cons_self))
    rw [← got] at safe
    exact (ih (fun ev h => scope ev (List.mem_cons_of_mem _ h))
      (f.extend ⟨safe.1.outside,safe.1.perm,safe.1.readable⟩)).trans safe.2
  | @receiver s u t i events pc actual rest ih =>
    have image := (access f).rxReceiverCode
    rw [target] at image
    have fetch := Quic.StreamDropRx.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.StreamDropRx.ARM64.program (a.b.receiver os.profile).entry).evalInst
        (Quic.StreamDropRx.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have safe := receiveStable (a.b.receiver os.profile).entry s i (localWrites e (scope _ List.mem_cons_self))
    rw [← got] at safe
    exact (ih (fun ev h => scope ev (List.mem_cons_of_mem _ h))
      (f.extend ⟨safe.1.outside,safe.1.perm,safe.1.readable⟩)).trans safe.2

end Quic.OnStopSending.ARM64
