import Proofs.QuicShellBindARM64Write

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


open Quic.ShellBind (Outcome Report)

theorem socket_absent_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 80 emptyReport none)
    {o : Outcome} (got : env.socket = none)
    (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .macos w.address.family)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t 460 (started .macos) none) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_macos (env := env) e input h
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_macos (env := env) (q := q) e pos rfl rfl
    params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosArm p 112 4 .none]) (run.append stub) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_pos out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_macos e grants reply true (decide_eq_true got)
    exact ⟨x,branch,atPC⟩

theorem socket_opened_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 80 emptyReport none)
    {o : Outcome} (got : env.socket = some fd)
    (out : o ≠ .socketFailed) :
    let q := Query.provider (ShellBind.socket .macos w.address.family)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t 120 (started .macos) (some fd)) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_macos (env := env) e input h
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_macos (env := env) (q := q) e pos rfl rfl
    params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosArm p 112 4 .none] ++ savedPlan p .macosArm) (run.append stub) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_neg out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_macos e grants reply false (by simp [got])
    rw [got] at result
    obtain ⟨y,save,held⟩ := saveHandle_macos (env := env) e atPC result
    exact ⟨y,branch.append save,held⟩

theorem socket_absent_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 88 emptyReport none)
    {o : Outcome} (got : env.socket = none)
    (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .windows w.address.family)
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 440 (started .windows) none) := by
  intro q
  obtain ⟨a,init,ha⟩ := store_started_windows (env := env) e h
  obtain ⟨v,run,pos,params⟩ := socketArgs_windows (env := env) e input ha
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_windows (env := env) (q := q) e pos rfl rfl
    params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsArm p 128 4 .none,cpu .bind .windowsArm p 132 4 .none]) (init.append (run.append stub)) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_pos out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_windows e grants reply true (decide_eq_true got)
    exact ⟨x,branch,atPC⟩

theorem socket_opened_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 88 emptyReport none)
    {o : Outcome} (got : env.socket = some fd)
    (out : o ≠ .socketFailed) :
    let q := Query.provider (ShellBind.socket .windows w.address.family)
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 140 (started .windows) (some fd) ∧ reg t 0 = fd) := by
  intro q
  obtain ⟨a,init,ha⟩ := store_started_windows (env := env) e h
  obtain ⟨v,run,pos,params⟩ := socketArgs_windows (env := env) e input ha
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_windows (env := env) (q := q) e pos rfl rfl
    params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsArm p 128 4 .none,cpu .bind .windowsArm p 132 4 .none] ++ savedPlan p .windowsArm) (init.append (run.append stub)) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_neg out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_windows e grants reply false (by simp [got])
    rw [got] at result
    obtain ⟨y,save,held⟩ := saveHandle_windows (env := env) e atPC result
    exact ⟨y,branch.append save,held⟩


end Quic.ShellUDP.Bind.ARM64.BindProof
