import Proofs.QuicShellBindX86Status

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
variable {r : Report} {o : Outcome}

theorem attach_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Encoded .linux p s w r fd u) :
    let q := Query.provider (ShellBind.bind .linux fd w.address)
    Block (model .linux) p u env q (one .linuxX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t (if env.bind.setWidth 32 ≠ 0 then 388 else 288) r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,params⟩ := args_attach_linux (env := env) e h
  have plain : Plain q := .attach _ _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxX86 p 280 6 .none,cpu .bind .linuxX86 p 286 2 .none]) run call rfl ?_
  intro t reply
  have code : nativeInt .linux (t.regs.rax) env.bind := reply.returned
  obtain ⟨v,test,out,same⟩ := test_attach_linux (env := env) e reply.toPositioned _ grants.bind code
  exact ⟨v,test,out⟩

theorem attach_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Encoded .macos p s w r fd u) (fit : fd.toNat < 2^31) :
    let q := Query.provider (ShellBind.bind .macos fd w.address)
    Block (model .macos) p u env q (one .macosX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t (if env.bind.setWidth 32 ≠ 0 then 473 else 379) r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,params⟩ := args_attach_macos (env := env) e h fit
  have plain : Plain q := .attach _ _
  obtain ⟨b,stub,arrived⟩ := bridge_attach_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosX86 p 375 2 .none,cpu .bind .macosX86 p 377 2 .none]) (run.append stub) call rfl ?_
  intro t reply
  have code : nativeInt .macos (t.regs.rax) env.bind := reply.returned
  obtain ⟨v,test,out,same⟩ := test_attach_macos (env := env) e reply.toPositioned _ grants.bind code
  exact ⟨v,test,out⟩

theorem attach_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Encoded .windows p s w r fd u) :
    let q := Query.provider (ShellBind.bind .windows fd w.address)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t (if env.bind.setWidth 32 ≠ 0 then 463 else 366) r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,params⟩ := args_attach_windows (env := env) e h
  have plain : Plain q := .attach _ _
  obtain ⟨b,stub,arrived⟩ := bridge_attach_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 362 2 .none,cpu .bind .windowsX86 p 364 2 .none]) (run.append stub) call rfl ?_
  intro t reply
  have code : nativeInt .windows (t.regs.rax) env.bind := reply.returned
  obtain ⟨v,test,out,same⟩ := test_attach_windows (env := env) e reply.toPositioned _ code.low
  exact ⟨v,test,out⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
