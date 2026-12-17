import Proofs.QuicShellBindX86Clear
import Proofs.QuicShellBindPlain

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

theorem possible {q : Query} (h : Plain q)
    (grants : ShellBind.Allowed (platform (profile os)) w env)
    (u : Cpu) : ∃ t, Reply os p env q u t := by
  obtain ⟨v,hv⟩ := h.response (a := profile os) grants p
  let ret (v : Word) (m : Mem) := {u with
    regs := {u.regs with rax := v, rsp := if os = OS.linux then u.regs.rsp else u.regs.rsp+8}
    rip := if os = OS.linux then u.rip+2 else u.mem.readSize .q u.regs.rsp
    ms := none
    mem := m
    flags := {u.flags with df := false}}
  exact ⟨ret v u.mem,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,hv _ _ _,fun _ _ => rfl⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
