import Proofs.QuicShellWaitX86Sleep



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (millis)

theorem pollWindows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w)
    (us : Nat) (u : Cpu) (h : WinReady p s w us u)
    (ok : us ≤ 60000000) (reply : Word) :
    let cs := pollScript .windows w.sockets us reply
    Executes (engine .windows p) p.ret u cs (Wait.requests .windowsX86 p cs) (Wait.Exit (model .windows) p s) := by
  intro cs
  dsimp only [cs]
  by_cases nil : w.sockets = []
  · rw [WinReady,if_pos (by rw [nil];rfl)] at h
    rw [nil]
    exact nap e us ok h.1 h.2.1 h.2.2
  rw [WinReady,if_neg (by simpa using nil)] at h
  have someFd : w.sockets.isEmpty = false := by simpa using nil
  have pos : w.sockets.length ≠ 0 := by simpa using nil
  let pause := Query.sleep (millis us)
  by_cases bad : reply.setWidth 32 = -1
  · have run := provider_windows e input h ok nil reply [⟨pause,.unit⟩]
      (Wait.checkPlan p .windowsX86 ++ (Wait.napPath .windowsX86 p pause ++ Wait.finishPath .windowsX86 p))
      (Wait.Exit (model .windows) p s) (by
        intro v state
        obtain ⟨a,loc,delay,status⟩ := state
        obtain ⟨z,branch,hz,pcz,kept⟩ := poll_error e a loc (status.trans bad)
        exact branch.thenRun (nap e us ok hz pcz (kept.trans delay)))
    simpa only [pollScript, ShellWait.schedule, someFd, Bool.false_eq_true, if_false,
      bad, if_true, List.map_cons, List.map_nil, waitQuery, Command.expose, Wait.requests,
      Wait.dispatch, Wait.sockets, pos, and_false, List.append_nil, List.append_assoc, pause] using run
  · have run := provider_windows e input h ok nil reply []
      (Wait.checkPlan p .windowsX86 ++ Wait.finishPath .windowsX86 p)
      (Wait.Exit (model .windows) p s) (by
        intro v state
        obtain ⟨a,loc,delay,status⟩ := state
        obtain ⟨z,branch,hz,pcz,kept⟩ := poll_ok e a loc (fun eq => bad (status.symm.trans eq))
        exact branch.thenRun (exit_windows e hz.toStable pcz))
    simpa only [pollScript, ShellWait.schedule, someFd, Bool.false_eq_true, if_false,
      bad, if_true, List.map_cons, List.map_nil, waitQuery, Command.expose, Wait.requests,
      Wait.dispatch, Wait.sockets, pos, and_false, List.append_nil, List.append_assoc, pause] using run

def windowsPoints (p : Key) (s : Cpu) (w : Resources) :
    Wait.Points .windows Cpu where
  time := fun sample => Returned p s w (Wait.micros .windows sample.answer.expose)
  loop := fun us i => Loop .windows p s w us i 83
  ready := WinReady p s w
  done := fun t => Stable .windows p s t ∧ t.rip = plus p.entry 156

theorem windowsFlow {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) :
    Wait.Flow (model .windows) p s w (windowsPoints p s w) := by
  refine ⟨?_,?_,slot_windows e input,stopWin e input,pollWindows e input,fun _ h => exit_windows e h.1 h.2⟩
  · intro sample
    cases sample with
    | windows x h => exact mono_windows e input (.windows x h)
  · intro sample now u h val
    exact duration_windows e input sample now h val

theorem windowsTotal : (model .windows).Total := by
  apply Wait.Flow.total rfl
  intro l p s e
  refine ⟨(show Loaded .wait .windows l p s from e).geometry,?_⟩
  intro w input
  exact ⟨windowsPoints p s w,windowsFlow e input⟩

theorem windows_equal : WindowsExpected := windowsTotal.equal

#print axioms windows_equal

end Quic.ShellTime.X86_64.WaitProof
