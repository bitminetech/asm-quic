import Proofs.QuicShellWaitARM64Provider



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem pollMac {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w)
    (us : Nat) (u : State) (h : Loop .macos p s w us w.sockets.length 144 u)
    (ok : us ≤ 60000000) (reply : Word) :
    let cs := pollScript .macos w.sockets us reply
    Executes (engine .macos p) p.ret u cs (Wait.requests .macosArm p cs) (Wait.Exit (model .macos) p s) := by
  apply provider_macos e input h ok reply [] (Wait.finishPath .macosArm p)
  intro v post
  exact exit_macos e post.1.toStable post.2.1

def macosPoints (p : Key) (s : State) (w : Resources) :
    Wait.Points .macos State where
  time := FirstMac p s w
  loop := fun us i => Loop .macos p s w us i 96
  ready := fun us => Loop .macos p s w us w.sockets.length 144
  done := fun t => Stable .macos p s t ∧ t.pc = plus p.entry 160

theorem macosFlow {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) :
    Wait.Flow (model .macos) p s w (macosPoints p s w) := by
  refine ⟨monoMac e input,?_,slot_macos e input,?_,pollMac e input,fun _ h => exit_macos e h.1 h.2⟩
  · intro sample now u h val
    exact duration_macos e input sample now h val
  · intro us u h
    obtain ⟨t,run,last⟩ := stop_macos e input h rfl
    exact ⟨t,run,last⟩

theorem macosTotal : (model .macos).Total := by
  apply Wait.Flow.total rfl
  intro l p s e
  refine ⟨(show Loaded .wait .macos l p s from e).geometry,?_⟩
  intro w input
  exact ⟨macosPoints p s w,macosFlow e input⟩

theorem macos_equal : MacosExpected := macosTotal.equal

#print axioms macos_equal

end Quic.ShellTime.ARM64.WaitProof
