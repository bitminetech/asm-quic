import Proofs.QuicShellBindChain
import Proofs.QuicShellBindARM64SocketResult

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

theorem socket_absent_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 80 emptyReport none)
    {o : Outcome} (got : env.socket = none)
    (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .linux w.address.family)
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t 416 emptyReport none) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_linux (env := env) e input h
  have plain : Plain q := .socket _ _ _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxArm p 120 4 .none,cpu .bind .linuxArm p 124 4 .none]) run call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_pos out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_linux e grants reply true (decide_eq_true got)
    exact ⟨x,branch,atPC⟩

theorem socket_opened_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 80 emptyReport none)
    {o : Outcome} (got : env.socket = some fd)
    (out : o ≠ .socketFailed) :
    let q := Query.provider (ShellBind.socket .linux w.address.family)
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t 132 emptyReport (some fd)) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_linux (env := env) e input h
  have plain : Plain q := .socket _ _ _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxArm p 120 4 .none,cpu .bind .linuxArm p 124 4 .none] ++ savedPlan p .linuxArm) run call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_neg out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_linux e grants reply false (by simp [got])
    rw [got] at result
    obtain ⟨y,save,held⟩ := saveHandle_linux (env := env) e atPC result
    exact ⟨y,branch.append save,held⟩


end Quic.ShellUDP.Bind.ARM64.BindProof
