import Proofs.QuicShellBindRISCV64Exit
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

open Quic.ShellBind (Outcome failure finish)
open Quic.ShellSockaddr.RISCV64 (read)
variable {o : Outcome}

def terminal_linux (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (env : Replies)
    (o : Outcome) (t : RAMMachine) : Prop :=
  match o with
  | .full => Begun c p s t 326
  | .startupFailed => Positioned c p s t 324 emptyReport none
  | .socketFailed => Positioned c p s t 324 (failure .linux env none) none
  | .retired fd => Positioned c p s t 324 (failure .linux env (some fd)) (some fd)
  | .bound fd =>
    At c p s t 13 302 ∧
    Published p ((model c).reader s) ((model c).reader t) (finish .linux w env (.bound fd))

theorem terminalRun_linux (e : Loaded c l p s)
    (outcome : (ShellBind.attempt .linux w env).outcome = o)
    (h : terminal_linux c p s w env o u) :
    Executes (engine c p env) p.ret u [] (finalStatus .linuxRV p o ++ finishPlan p .linuxRV)
      ((model c).Post p s w env) := by
  have result : ShellBind.result .linux w env = finish .linux w env o := by
    rw [ShellBind.result,outcome]
  cases o <;> simp only [terminal_linux] at h
  · refine conclude_linux e h.toAt ?_ ?_
    · rw [result]
      exact h.status
    · rw [result]
      intro x hit
      change read u (c.physical x) = read s (c.physical x)
      unfold Quic.ShellSockaddr.RISCV64.read
      rw [h.untouched _ (outsideFrame e x hit)]
  · refine failure_linux e h.toAt (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_linux e h.toAt (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine failure_linux e h.toAt (by rw [result];rfl) ?_
    rw [result]
    exact Draft.publish h.draft w.sockets
  · refine success_linux e h.1 (by rw [result];rfl) ?_
    rw [result];exact h.2

theorem noRoom_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (full : 4 ≤ w.sockets.length) :
    ∃ t, Segment (engine c p env) p.ret s (beginPlan p .linuxRV) t ∧
      terminal_linux c p s w env .full t :=
  begin_linux e input true (decide_eq_true full)

theorem retired_linux (e : Loaded c l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 306 (started .linux) (some fd))
    (_acquired : env.socket = some fd) :
    let q := Query.provider (.close fd)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => terminal_linux c p s w env (.retired fd) t) :=
  retire_linux e grants h

theorem unavailable_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 68 emptyReport none)
    (absent : env.socket = none) (out : o = .socketFailed) :
    let q := Query.provider (ShellBind.socket .linux w.address.family)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => terminal_linux c p s w env .socketFailed t) :=
  socket_absent_linux e input grants h absent out

end Quic.ShellUDP.Bind.RISCV64.BindProof
