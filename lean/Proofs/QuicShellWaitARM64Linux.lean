import Proofs.QuicShellWaitARM64Poll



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


theorem pollLinux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w)
    (us : Nat) (u : State) (h : Loop .linux p s w us w.sockets.length 180 u)
    (_ok : us ≤ 60000000) (reply : Word) :
    let cs := pollScript .linux w.sockets us reply
    Executes (engine .linux p) p.ret u cs (Wait.requests .linuxArm p cs) (Wait.Exit (model .linux) p s) := by
  obtain ⟨t,setup,f,loc,call,within⟩ := pollQuery e input h
  obtain ⟨early,gate⟩ := syscall204 e f loc
  refine setup.thenRun (cs := [⟨request w us,.word reply⟩])
    (ys := .native (some ⟨plus p.entry 204,4,[]⟩) .kernel (request w us) :: Wait.finishPath .linuxArm p) ?_
  refine .invoke early gate call.ready (wordPossible _ _ reply) ?_
  intro v r
  change Reply .linux p t .kernel (.word reply) v at r
  obtain ⟨act,pos⟩ := call.after e.geometry r within
  exact exit_linux e act.toStable pos

def linuxPoints (p : Key) (s : State) (w : Resources) :
    Wait.Points .linux State where
  time := FirstLinux p s w
  loop := fun us i => Loop .linux p s w us i 132
  ready := fun us => Loop .linux p s w us w.sockets.length 180
  done := fun t => Stable .linux p s t ∧ t.pc = plus p.entry 208

theorem linuxFlow {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) :
    Wait.Flow (model .linux) p s w (linuxPoints p s w) := by
  refine ⟨monoLinux e input,?_,slot_linux e input,?_,pollLinux e input,fun _ h => exit_linux e h.1 h.2⟩
  · intro sample now u h val
    exact duration_linux e input sample now h val
  · intro us u h
    obtain ⟨t,run,last⟩ := stop_linux e input h rfl
    exact ⟨t,run,last⟩

theorem linuxTotal : (model .linux).Total := by
  apply Wait.Flow.total rfl
  intro l p s e
  refine ⟨(show Loaded .wait .linux l p s from e).geometry,?_⟩
  intro w input
  exact ⟨linuxPoints p s w,linuxFlow e input⟩

theorem linux_equal : LinuxExpected := linuxTotal.equal

#print axioms linux_equal

end Quic.ShellTime.ARM64.WaitProof
