import Proofs.QuicShellBindX86Write

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellBind (Outcome Report)

set_option maxHeartbeats 400000

theorem socketPre_macos (u : Cpu) (p : Key) (w : Input)
    (h : Arguments .macosX86 p (.api 0) (args .macos u) u.mem.read (u.mem.readSize .d)
      (.provider (ShellBind.socket .macos w.address.family))) :
    preArgs .macos p u (.api 0) (.provider (ShellBind.socket .macos w.address.family)) := by
  intro m _
  simp only [ShellBind.socket,Arguments,args,reduceCtorEq,if_false,if_true] at h ⊢
  exact h

theorem socket_absent_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 73 emptyReport none)
    {o : Outcome} (got : env.socket = none)
    (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .macos w.address.family)
    Block (model .macos) p u env q (one .macosX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t 491 (started .macos) none) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_macos (env := env) e input h
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_macos (env := env) (q := q) e pos rfl rfl
    (socketPre_macos _ _ _ params)
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosX86 p 103 2 .none,cpu .bind .macosX86 p 105 6 .none]) (run.append stub) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_pos out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_macos e grants reply true (decide_eq_true got)
    exact ⟨x,branch,atPC⟩

theorem socket_opened_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 73 emptyReport none)
    {o : Outcome} (got : env.socket = some fd)
    (out : o ≠ .socketFailed) :
    let q := Query.provider (ShellBind.socket .macos w.address.family)
    Block (model .macos) p u env q (one .macosX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t 114 (started .macos) (some fd)) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_macos (env := env) e input h
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_macos (env := env) (q := q) e pos rfl rfl
    (socketPre_macos _ _ _ params)
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosX86 p 103 2 .none,cpu .bind .macosX86 p 105 6 .none] ++ savedPlan p .macosX86) (run.append stub) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_neg out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_macos e grants reply false (by simp [got])
    rw [got] at result
    obtain ⟨y,save,held⟩ := saveHandle_macos (env := env) e atPC result
    exact ⟨y,branch.append save,held⟩

set_option maxHeartbeats 400000

theorem socketPre_windows (u : Cpu) (p : Key) (w : Input)
    (h : Arguments .windowsX86 p (.api 0) (args .windows u) u.mem.read (u.mem.readSize .d)
      (.provider (ShellBind.socket .windows w.address.family))) :
    preArgs .windows p u (.api 0) (.provider (ShellBind.socket .windows w.address.family)) := by
  intro m _
  simp only [ShellBind.socket,Arguments,args,reduceCtorEq,if_false,if_true] at h ⊢
  exact h

theorem socket_absent_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 86 emptyReport none)
    {o : Outcome} (got : env.socket = none)
    (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .windows w.address.family)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 481 (started .windows) none) := by
  intro q
  obtain ⟨a,init,ha⟩ := store_started_windows (env := env) e h
  obtain ⟨v,run,pos,params⟩ := socketArgs_windows (env := env) e input ha
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_windows (env := env) (q := q) e pos rfl rfl
    (socketPre_windows _ _ _ params)
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 129 4 .none,cpu .bind .windowsX86 p 133 6 .none]) (init.append (run.append stub)) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_pos out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_windows e grants reply true (decide_eq_true got)
    exact ⟨x,branch,atPC⟩

theorem socket_opened_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 86 emptyReport none)
    {o : Outcome} (got : env.socket = some fd)
    (out : o ≠ .socketFailed) :
    let q := Query.provider (ShellBind.socket .windows w.address.family)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 142 (started .windows) (some fd)) := by
  intro q
  obtain ⟨a,init,ha⟩ := store_started_windows (env := env) e h
  obtain ⟨v,run,pos,params⟩ := socketArgs_windows (env := env) e input ha
  have plain : Plain q := .socket _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_socket_windows (env := env) (q := q) e pos rfl rfl
    (socketPre_windows _ _ _ params)
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 129 4 .none,cpu .bind .windowsX86 p 133 6 .none] ++ savedPlan p .windowsX86) (init.append (run.append stub)) call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_neg out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_windows e grants reply false (by simp [got])
    rw [got] at result
    obtain ⟨y,save,held⟩ := saveHandle_windows (env := env) e atPC result
    exact ⟨y,branch.append save,held⟩


end Quic.ShellUDP.Bind.X86_64.BindProof
