import Proofs.QuicShellBindARM64Exit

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

open Quic.ShellBind (Outcome failure finish)
variable {o : Outcome}

def terminal_linux (p : Key) (s : State) (w : Input) (env : Replies)
    (o : Outcome) (t : State) : Prop :=
  match o with
  | .full => Begun .linux p s t 420
  | .startupFailed => Positioned .linux p s t 416 emptyReport none
  | .socketFailed => Positioned .linux p s t 416 (failure .linux env none) none
  | .retired fd => Positioned .linux p s t 416 (failure .linux env (some fd)) (some fd)
  | .bound fd =>
    Stable .linux p s t ∧ t.pc = plus p.entry 388 ∧
    Published p ((model .linux).reader s) ((model .linux).reader t) (finish .linux w env (.bound fd))

theorem terminalRun_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (outcome : (ShellBind.attempt .linux w env).outcome = o)
    (h : terminal_linux p s w env o u) :
    Executes (engine .linux p env) p.ret u [] (finalStatus .linuxArm p o ++ finishPlan p .linuxArm)
      ((model .linux).Post p s w env) := by
  have result : ShellBind.result .linux w env = finish .linux w env o := by
    rw [ShellBind.result,outcome]
  cases o <;> simp only [terminal_linux] at h
  · refine conclude_linux e h.toStable h.here ?_ ?_
    · rw [result]
      exact congrArg some h.status
    · rw [result]
      intro x hit
      exact h.untouched.outside x (outsideFrame e.geometry x hit)
  · refine failure_linux e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_linux e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_linux e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine success_linux e h.1 h.2.1 (by rw [result];rfl) ?_
    rw [result];exact h.2.2

theorem noRoom_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    ∃ t, Segment (engine .linux p env) p.ret s (beginPlan p .linuxArm) t ∧
      terminal_linux p s w env .full t :=
  begin_linux e input true (decide_eq_true full)

theorem retired_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 396 (started .linux) (some fd))
    (_acquired : env.socket = some fd) :
    let q := Query.provider (.close fd)
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (fun t => terminal_linux p s w env (.retired fd) t) :=
  retire_linux e grants h

theorem unavailable_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 80 emptyReport none)
    (absent : env.socket = none) (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .linux w.address.family)
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (fun t => terminal_linux p s w env .socketFailed t) :=
  socket_absent_linux e input grants h absent out

def terminal_macos (p : Key) (s : State) (w : Input) (env : Replies)
    (o : Outcome) (t : State) : Prop :=
  match o with
  | .full => Begun .macos p s t 464
  | .startupFailed => Positioned .macos p s t 460 emptyReport none
  | .socketFailed => Positioned .macos p s t 460 (failure .macos env none) none
  | .retired fd => Positioned .macos p s t 460 (failure .macos env (some fd)) (some fd)
  | .bound fd =>
    Stable .macos p s t ∧ t.pc = plus p.entry 436 ∧
    Published p ((model .macos).reader s) ((model .macos).reader t) (finish .macos w env (.bound fd))

theorem terminalRun_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (outcome : (ShellBind.attempt .macos w env).outcome = o)
    (h : terminal_macos p s w env o u) :
    Executes (engine .macos p env) p.ret u [] (finalStatus .macosArm p o ++ finishPlan p .macosArm)
      ((model .macos).Post p s w env) := by
  have result : ShellBind.result .macos w env = finish .macos w env o := by
    rw [ShellBind.result,outcome]
  cases o <;> simp only [terminal_macos] at h
  · refine conclude_macos e h.toStable h.here ?_ ?_
    · rw [result]
      exact congrArg some h.status
    · rw [result]
      intro x hit
      exact h.untouched.outside x (outsideFrame e.geometry x hit)
  · refine failure_macos e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_macos e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_macos e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine success_macos e h.1 h.2.1 (by rw [result];rfl) ?_
    rw [result];exact h.2.2

theorem noRoom_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    ∃ t, Segment (engine .macos p env) p.ret s (beginPlan p .macosArm) t ∧
      terminal_macos p s w env .full t :=
  begin_macos e input true (decide_eq_true full)

theorem retired_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 444 (started .macos) (some fd))
    (_acquired : env.socket = some fd) :
    let q := Query.provider (.close fd)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => terminal_macos p s w env (.retired fd) t) :=
  retire_macos e grants h

theorem unavailable_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 80 emptyReport none)
    (absent : env.socket = none) (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .macos w.address.family)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => terminal_macos p s w env .socketFailed t) :=
  socket_absent_macos e input grants h absent out

def terminal_windows (p : Key) (s : State) (w : Input) (env : Replies)
    (o : Outcome) (t : State) : Prop :=
  match o with
  | .full => Begun .windows p s t 452
  | .startupFailed => Positioned .windows p s t 448 emptyReport none
  | .socketFailed => Positioned .windows p s t 448 (failure .windows env none) none
  | .retired fd => Positioned .windows p s t 448 (failure .windows env (some fd)) (some fd)
  | .bound fd =>
    Stable .windows p s t ∧ t.pc = plus p.entry 416 ∧
    Published p ((model .windows).reader s) ((model .windows).reader t) (finish .windows w env (.bound fd))

theorem terminalRun_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (outcome : (ShellBind.attempt .windows w env).outcome = o)
    (h : terminal_windows p s w env o u) :
    Executes (engine .windows p env) p.ret u [] (finalStatus .windowsArm p o ++ finishPlan p .windowsArm)
      ((model .windows).Post p s w env) := by
  have result : ShellBind.result .windows w env = finish .windows w env o := by
    rw [ShellBind.result,outcome]
  cases o <;> simp only [terminal_windows] at h
  · refine conclude_windows e h.toStable h.here ?_ ?_
    · rw [result]
      exact congrArg some h.status
    · rw [result]
      intro x hit
      exact h.untouched.outside x (outsideFrame e.geometry x hit)
  · refine failure_windows e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_windows e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_windows e h.toStable h.here (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine success_windows e h.1 h.2.1 (by rw [result];rfl) ?_
    rw [result];exact h.2.2

theorem noRoom_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    ∃ t, Segment (engine .windows p env) p.ret s (beginPlan p .windowsArm) t ∧
      terminal_windows p s w env .full t :=
  begin_windows e input true (decide_eq_true full)

theorem retired_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 424 (started .windows) (some fd))
    (_acquired : env.socket = some fd) :
    let q := Query.provider (.close fd)
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 440
        {failure .windows env (some fd) with cleanup := 0} (some fd)) :=
  retire_windows e grants h

theorem cleaned_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env) (d : Option Word)
    (h : Positioned .windows p s u 440
      {failure .windows env d with cleanup := 0} d) :
    let q := Query.provider .cleanup
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (terminal_windows p s w env (finalError d)) := by
  cases d <;> exact cleanup_windows e grants h

theorem unavailable_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 88 emptyReport none)
    (absent : env.socket = none) (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .windows w.address.family)
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 440
        {failure .windows env none with cleanup := 0} none) :=
  socket_absent_windows e input grants h absent out

end Quic.ShellUDP.Bind.ARM64.BindProof
