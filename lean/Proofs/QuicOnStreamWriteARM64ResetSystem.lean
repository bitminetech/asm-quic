import Proofs.QuicOnStreamWriteARM64ResetExit
import Proofs.QuicOnStreamWriteARM64ResetWrapperStep
import Proofs.QuicOnStreamWriteARM64ResetDropStep
import Proofs.QuicOnStreamWriteARM64ResetReceiveStep
import Proofs.QuicOnStreamWriteARM64ResetReleaseStep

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


open Cleanup

set_option maxHeartbeats 1700000

theorem reset_steps (e : Loaded load a) {es}
    (run : Quic.StreamResetLocal.ARM64.FullSteps a.b.reset a.b.drop (((a.b.resetBuffers os.profile).receiver os.profile).entry) a.b.release es s t)
    (fr : Framed a s)
    (scope : ∀ event ∈ es, StreamResetLocal.Registered.inScope os.profile (a.b.resetBuffers os.profile) event) :
    (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
  induction run with
  | stop => rfl
  | @wrapper s u t i events pc actual rest ih =>
    have fetch := Quic.StreamResetLocal.ARM64.fetch_instruction (fr.text e).reset i
    rw [← pc] at fetch
    have got : u = (Quic.StreamResetLocal.ARM64.program a.b.reset).evalInst
        (Quic.StreamResetLocal.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have kept : Preserved a s u := by
      rw [got];exact reset_preserved _ i (stores e (scope _ List.mem_cons_self))
    exact (ih (fr.extend kept.1) (fun event h => scope _ (List.mem_cons_of_mem _ h))).trans kept.2
  | @drop s u t i events pc actual rest ih =>
    have fetch := Quic.StreamDrop.ARM64.fetch_instruction (fr.text e).drop i
    rw [← pc] at fetch
    have got : u = (Quic.StreamDrop.ARM64.program a.b.drop).evalInst
        (Quic.StreamDrop.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have kept : Preserved a s u := by
      rw [got];exact drop_preserved _ i (stores e (scope _ List.mem_cons_self))
    exact (ih (fr.extend kept.1) (fun event h => scope _ (List.mem_cons_of_mem _ h))).trans kept.2
  | @receiver s u t i events pc actual rest ih =>
    have dropSite : a.calls.drop.linkedEntry = (StreamDrop.Registered.linkMap os.profile).entry :=
      e.link.drop.dest.trans (by cases os <;> rfl)
    have receiver := e.link.nested.targets e.located.drop dropSite
    have image := (fr.text e).receive
    rw [receiver.1] at image
    change Quic.StreamDropRx.ARM64.HasImage ((a.b.resetBuffers os.profile).receiver os.profile).entry s.mem at image
    have fetch := Quic.StreamDropRx.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.StreamDropRx.ARM64.program ((a.b.resetBuffers os.profile).receiver os.profile).entry).evalInst
        (Quic.StreamDropRx.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have kept : Preserved a s u := by
      rw [got];exact receive_preserved _ i (stores e (scope _ List.mem_cons_self))
    exact (ih (fr.extend kept.1) (fun event h => scope _ (List.mem_cons_of_mem _ h))).trans kept.2
  | @callee s u t i events pc actual rest ih =>
    have fetch := Quic.HeapFree.ARM64.fetch_instruction (fr.text e).release i
    rw [← pc] at fetch
    have got : u = (Quic.HeapFree.ARM64.program a.b.release).evalInst
        (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have kept : Preserved a s u := by
      rw [got];exact release_preserved _ i (stores e (scope _ List.mem_cons_self))
    exact (ih (fr.extend kept.1) (fun event h => scope _ (List.mem_cons_of_mem _ h))).trans kept.2

theorem reset_system (e : Loaded load a) (k : ResetReady a s)
    {i : ResetInput a s} {es}
    (h : Quic.StreamResetLocal.ARM64.Completed a.calls.reset (resetCall a s i) es t) :
    (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) :=
  reset_steps e h.path.1 k.frame h.scope

end Quic.OnStreamWrite.ARM64
