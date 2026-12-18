import Proofs.QuicOnResetStreamARM64System


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamDropRx.ARM64 (Steps)
open Quic.StreamDropRx.Registered (eventAllowed)

theorem system (e : Loaded load a) (lease : DropLease a) {es : List Event}
    (run : Steps a.b.dropEntry a.b.heapEntry es s t)
    (scope : ∀ ev ∈ es, eventAllowed os.profile (a.b.drop os.profile) ev)
    (f : Framed a s) : (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
  have access {s : State} (f : Framed a s) : DropPlatform a s := by
    apply lease s _ (MemoryFrame.perm f)
    intro v live
    have h := e.geometry.codeProtected live
    exact MemoryFrame.outside f v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))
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
    have fetch := Quic.StreamDropRx.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.StreamDropRx.ARM64.program a.b.dropEntry).evalInst
        (Quic.StreamDropRx.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have safe := receiveStable a.b.dropEntry s i (localWrites e (scope _ List.mem_cons_self))
    rw [← got] at safe
    exact (ih (fun ev h => scope ev (List.mem_cons_of_mem _ h))
      (f.extend ⟨safe.1.outside,safe.1.perm,safe.1.readable⟩)).trans safe.2

end Quic.OnResetStream.ARM64
