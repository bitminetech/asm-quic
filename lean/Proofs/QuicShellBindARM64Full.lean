import Proofs.QuicShellBindARM64Begin

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

theorem outsideFrame (g : Geometry .bind (profile os) p) (v : Address)
    (hit : (p.buffer .bind).Contains v ∨ p.part.Contains v) :
    ¬ (p.stack .bind (profile os)).Contains v :=
  hit.elim (g.apart v) (fun h a => (g.listApart _ h).1 (.inl a))

theorem full_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    Executes (engine .linux p env) p.ret s (script w (ShellBind.attempt (platform .linuxArm) w env))
      ((model .linux).actions p w env) ((model .linux).Post p s w env) := by
  obtain ⟨u,head,h⟩ := begin_linux (env := env) e input true (decide_eq_true full)
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_linux (env := env) e h.toStable h.here
  have post : (model .linux).Post p s w env v := by
    refine ⟨abi,?_,?_⟩
    · intro x away
      change v.mem.read8 x = _
      rw [mem]
      exact h.untouched.outside x (fun hx => away (.inl (.inl hx)))
    · constructor
      · simpa [ShellBind.result,ShellBind.attempt,full,ShellBind.finish] using
          (show (model .linux).status v = some 1 from congrArg some (code.trans h.status))
      · simp only [ShellBind.result,ShellBind.attempt,if_pos full,ShellBind.finish,Published]
        intro x hit
        change v.mem.read8 x = _
        rw [mem]
        exact h.untouched.outside x (outsideFrame e.geometry x hit)
  have run : Segment (engine .linux p env) p.ret s (beginPlan p .linuxArm ++ finishPlan p .linuxArm) v :=
    head.append tail
  have path : (model .linux).actions p w env = beginPlan p .linuxArm ++ finishPlan p .linuxArm := by
    change plan .linuxArm p w.sockets.length w.address.family
      (script w (ShellBind.attempt (platform .linuxArm) w env))
      (ShellBind.attempt (platform .linuxArm) w env).outcome = _
    simp [ShellBind.attempt,full,plan,script,finalStatus]
  rw [path,ShellBind.attempt,if_pos full]
  apply run.thenRun (ys := [])
  exact .done (congrArg some back) post


theorem full_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    Executes (engine .macos p env) p.ret s (script w (ShellBind.attempt (platform .macosArm) w env))
      ((model .macos).actions p w env) ((model .macos).Post p s w env) := by
  obtain ⟨u,head,h⟩ := begin_macos (env := env) e input true (decide_eq_true full)
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_macos (env := env) e h.toStable h.here
  have post : (model .macos).Post p s w env v := by
    refine ⟨abi,?_,?_⟩
    · intro x away
      change v.mem.read8 x = _
      rw [mem]
      exact h.untouched.outside x (fun hx => away (.inl (.inl hx)))
    · constructor
      · simpa [ShellBind.result,ShellBind.attempt,full,ShellBind.finish] using
          (show (model .macos).status v = some 1 from congrArg some (code.trans h.status))
      · simp only [ShellBind.result,ShellBind.attempt,if_pos full,ShellBind.finish,Published]
        intro x hit
        change v.mem.read8 x = _
        rw [mem]
        exact h.untouched.outside x (outsideFrame e.geometry x hit)
  have run : Segment (engine .macos p env) p.ret s (beginPlan p .macosArm ++ finishPlan p .macosArm) v :=
    head.append tail
  have path : (model .macos).actions p w env = beginPlan p .macosArm ++ finishPlan p .macosArm := by
    change plan .macosArm p w.sockets.length w.address.family
      (script w (ShellBind.attempt (platform .macosArm) w env))
      (ShellBind.attempt (platform .macosArm) w env).outcome = _
    simp [ShellBind.attempt,full,plan,script,finalStatus]
  rw [path,ShellBind.attempt,if_pos full]
  apply run.thenRun (ys := [])
  exact .done (congrArg some back) post


theorem full_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    Executes (engine .windows p env) p.ret s (script w (ShellBind.attempt (platform .windowsArm) w env))
      ((model .windows).actions p w env) ((model .windows).Post p s w env) := by
  obtain ⟨u,head,h⟩ := begin_windows (env := env) e input true (decide_eq_true full)
  obtain ⟨v,tail,back,abi,code,mem⟩ := finish_windows (env := env) e h.toStable h.here
  have post : (model .windows).Post p s w env v := by
    refine ⟨abi,?_,?_⟩
    · intro x away
      change v.mem.read8 x = _
      rw [mem]
      exact h.untouched.outside x (fun hx => away (.inl (.inl hx)))
    · constructor
      · simpa [ShellBind.result,ShellBind.attempt,full,ShellBind.finish] using
          (show (model .windows).status v = some 1 from congrArg some (code.trans h.status))
      · simp only [ShellBind.result,ShellBind.attempt,if_pos full,ShellBind.finish,Published]
        intro x hit
        change v.mem.read8 x = _
        rw [mem]
        exact h.untouched.outside x (outsideFrame e.geometry x hit)
  have run : Segment (engine .windows p env) p.ret s (beginPlan p .windowsArm ++ finishPlan p .windowsArm) v :=
    head.append tail
  have path : (model .windows).actions p w env = beginPlan p .windowsArm ++ finishPlan p .windowsArm := by
    change plan .windowsArm p w.sockets.length w.address.family
      (script w (ShellBind.attempt (platform .windowsArm) w env))
      (ShellBind.attempt (platform .windowsArm) w env).outcome = _
    simp [ShellBind.attempt,full,plan,script,finalStatus]
  rw [path,ShellBind.attempt,if_pos full]
  apply run.thenRun (ys := [])
  exact .done (congrArg some back) post


end Quic.ShellUDP.Bind.ARM64.BindProof
