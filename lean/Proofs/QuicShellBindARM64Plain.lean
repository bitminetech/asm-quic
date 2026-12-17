import Proofs.QuicShellBindARM64Clear
import Proofs.QuicShellBindPlain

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

theorem possible {q : Query} (h : Plain q)
    (grants : ShellBind.Allowed (platform (profile os)) w env)
    (u : State) : ∃ t, Reply os p env q u t := by
  obtain ⟨v,hv⟩ := h.response (a := profile os) grants p
  let ret (v : Word) (m : Memory) := {u with
    status := .Running
    mem := m
    regs := u.regs.write 0 v, pc := if os = OS.linux then u.pc+4 else reg u 30}
  have keeps (v : Word) (m : Memory) : Preserved u (ret v m) := by
    refine ⟨?_,fun _ _ _ => rfl,rfl⟩
    intro j lo hi
    have nz : j ≠ 0#5 := by intro eq;subst j;revert lo;decide
    simp [reg,ret,RegFile.read,RegFile.write,nz,Ne.symm nz]
  exact ⟨ret v u.mem,rfl,rfl,rfl,keeps _ _,fun _ _ => rfl,hv _ _ _,rfl,fun _ _ ok => ok⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
