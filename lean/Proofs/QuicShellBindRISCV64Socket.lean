import Proofs.QuicShellBindChain
import Proofs.QuicShellBindRISCV64SocketResult
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}


open Quic.ShellBind (Outcome Report)

theorem socket_absent_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 68 emptyReport none)
    {o : Outcome} (got : env.socket = none)
    (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .linux w.address.family)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t 324 emptyReport none) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_linux (env := env) e h input
  have plain : Plain q := .socket _ _ _
  have call := kernel e grants pos (by decide) (by decide) plain params
  refine Block.chain (zs := [cpu .bind .linuxRV p 100 2 .none,cpu .bind .linuxRV p 102 2 .none,cpu .bind .linuxRV p 104 4 .none]) run call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_pos out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_linux e grants reply true (decide_eq_true got)
    exact ⟨x,branch,atPC⟩

theorem socket_opened_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 68 emptyReport none)
    {o : Outcome} (got : env.socket = some fd)
    (out : o ≠ .socketFailed) :
    let q := Query.provider (ShellBind.socket .linux w.address.family)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t 110 emptyReport (some fd)) := by
  intro q
  obtain ⟨v,run,pos,params⟩ := socketArgs_linux (env := env) e h input
  have plain : Plain q := .socket _ _ _
  have call := kernel e grants pos (by decide) (by decide) plain params
  refine Block.chain (zs := [cpu .bind .linuxRV p 100 2 .none,cpu .bind .linuxRV p 102 2 .none,cpu .bind .linuxRV p 104 4 .none] ++ savedPlan p .linuxRV) run call ?_ ?_
  · simp only [q,ShellBind.socket,one,if_neg out]
    cases w.address.family <;> rfl
  · intro t reply
    obtain ⟨x,branch,atPC,result⟩ := socketResult_linux e grants reply false (by simp [got])
    rw [got] at result
    obtain ⟨y,save,held⟩ := saveHandle_linux (env := env) e atPC result
    exact ⟨y,branch.append save,held⟩


end Quic.ShellUDP.Bind.RISCV64.BindProof
