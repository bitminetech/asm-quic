import Proofs.QuicShellBindX86Test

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

theorem only_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (input : Inputs .linux ((model .linux).reader s) p w) (v6 : w.address.family = .ipv6)
    (h : Positioned .linux p s u 120 r (some fd)) :
    let q := Query.provider (ShellBind.only .linux fd)
    Block (model .linux) p u env q (one .linuxX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t (if env.only.setWidth 32 ≠ 0 then 388 else 174) r (some fd)) := by
  intro q
  obtain ⟨v,route,hv⟩ := family_linux (env := env) e h input
  rw [v6,if_neg (by decide)] at hv
  obtain ⟨x,store,hx,value⟩ := prime_only_linux (env := env) e hv
  obtain ⟨a,run,pos,_,params⟩ := args_only_linux (env := env) e hx value
  have plain : Plain q := .option _ _ _ _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxX86 p 166 2 .none,cpu .bind .linuxX86 p 168 6 .none]) (route.append (store.append run)) call rfl ?_
  intro t reply
  have code : nativeInt .linux (t.regs.rax) env.only := reply.returned
  obtain ⟨v,test,out,_⟩ := test_only_linux (env := env) e reply.toPositioned _ code.low
  exact ⟨v,test,out⟩

theorem only_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (input : Inputs .macos ((model .macos).reader s) p w) (v6 : w.address.family = .ipv6)
    (h : Positioned .macos p s u 224 r (some fd)) (fit : fd.toNat < 2^31) :
    let q := Query.provider (ShellBind.only .macos fd)
    Block (model .macos) p u env q (one .macosX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t (if env.only.setWidth 32 ≠ 0 then 473 else 276) r (some fd)) := by
  intro q
  obtain ⟨v,route,hv⟩ := family_macos (env := env) e h input
  rw [v6,if_neg (by decide)] at hv
  obtain ⟨x,store,hx,value⟩ := prime_only_macos (env := env) e hv
  obtain ⟨a,run,pos,_,params⟩ := args_only_macos (env := env) e hx fit value
  have plain : Plain q := .option _ _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_only_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosX86 p 268 2 .none,cpu .bind .macosX86 p 270 6 .none]) (route.append (store.append (run.append stub))) call rfl ?_
  intro t reply
  have code : nativeInt .macos (t.regs.rax) env.only := reply.returned
  obtain ⟨v,test,out,_⟩ := test_only_macos (env := env) e reply.toPositioned _ code.low
  exact ⟨v,test,out⟩

theorem only_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (input : Inputs .windows ((model .windows).reader s) p w) (v6 : w.address.family = .ipv6)
    (h : Positioned .windows p s u 196 r (some fd)) :
    let q := Query.provider (ShellBind.only .windows fd)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t (if env.only.setWidth 32 ≠ 0 then 463 else 252) r (some fd)) := by
  intro q
  obtain ⟨v,route,hv⟩ := family_windows (env := env) e h input
  rw [v6,if_neg (by decide)] at hv
  obtain ⟨x,store,hx,value⟩ := prime_only_windows (env := env) e hv
  obtain ⟨a,run,pos,_,params⟩ := args_only_windows (env := env) e hx value
  have plain : Plain q := .option _ _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_only_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 244 2 .none,cpu .bind .windowsX86 p 246 6 .none]) (route.append (store.append (run.append stub))) call rfl ?_
  intro t reply
  have code : nativeInt .windows (t.regs.rax) env.only := reply.returned
  obtain ⟨v,test,out,_⟩ := test_only_windows (env := env) e reply.toPositioned _ code.low
  exact ⟨v,test,out⟩

theorem ioctl_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 142 r (some fd)) :
    let q := Query.provider (.ioctl fd 0x8004667e 1)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t (if env.nonblock ≠ 0 then 463 else 176) r (some fd)) := by
  intro q
  obtain ⟨x,store,hx,value⟩ := prime_ioctl_windows (env := env) e h
  obtain ⟨a,run,pos,_,params⟩ := args_ioctl_windows (env := env) e hx value
  have plain : Plain q := .ioctl _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_ioctl_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 168 2 .none,cpu .bind .windowsX86 p 170 6 .none]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  obtain ⟨v,test,out,_⟩ := test_ioctl_windows (env := env) e reply.toPositioned env.nonblock reply.returned
  exact ⟨v,test,out⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
