import Proofs.QuicShellBindARM64NameReply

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
variable {r : Report} {o : Outcome}

def Named (os : OS) (p : Key) (w : Input) (env : Replies) (m : Memory) :=
  Delivered (profile os) p w.address.family env m.read8 (familyWord os m) (m.readSized .W32 false)

theorem name_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 292 r (some fd)) :
    let q := Query.provider (.name fd w.address.family 32)
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t (if env.name.setWidth 32 ≠ 0 then 396 else 328) r (some fd) ∧
        (env.name.setWidth 32 = 0 → Named .linux p w env t.mem)) := by
  intro q
  obtain ⟨x,store,hx,value⟩ := prime_name_linux (env := env) e h
  obtain ⟨a,run,pos,params⟩ := args_name_linux (env := env) e w hx value
  have call := kernelName (env := env) e pos (by decide) rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxArm p 320 4 .none,cpu .bind .linuxArm p 324 4 .none]) (store.append run) call rfl ?_
  intro t reply
  have code : nativeInt .linux (reg t 0) env.name := reply.returned.1
  obtain ⟨v,test,out,same⟩ := test_name_linux (env := env) e reply.toPositioned _ grants.name code
  refine ⟨v,test,out,?_⟩
  intro ok
  rw [same];exact reply.returned.2 ok

theorem name_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 348 r (some fd)) :
    let q := Query.provider (.name fd w.address.family 32)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t (if env.name.setWidth 32 ≠ 0 then 444 else 376) r (some fd) ∧
        (env.name.setWidth 32 = 0 → Named .macos p w env t.mem)) := by
  intro q
  obtain ⟨x,store,hx,value⟩ := prime_name_macos (env := env) e h
  obtain ⟨a,run,pos,params⟩ := args_name_macos (env := env) e w hx value
  obtain ⟨b,stub,arrived⟩ := bridge_name_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.name e.geometry arrived
  refine Block.chain (zs := [cpu .bind .macosArm p 372 4 .none]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  have code : nativeInt .macos (reg t 0) env.name := reply.returned.1
  obtain ⟨v,test,out,same⟩ := test_name_macos (env := env) e reply.toPositioned _ grants.name code
  refine ⟨v,test,out,?_⟩
  intro ok
  rw [same];exact reply.returned.2 ok

theorem name_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 328 r (some fd)) :
    let q := Query.provider (.name fd w.address.family 32)
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t (if env.name.setWidth 32 ≠ 0 then 424 else 356) r (some fd) ∧
        (env.name.setWidth 32 = 0 → Named .windows p w env t.mem)) := by
  intro q
  obtain ⟨x,store,hx,value⟩ := prime_name_windows (env := env) e h
  obtain ⟨a,run,pos,params⟩ := args_name_windows (env := env) e w hx value
  obtain ⟨b,stub,arrived⟩ := bridge_name_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.name e.geometry arrived
  refine Block.chain (zs := [cpu .bind .windowsArm p 352 4 .none]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  have code : nativeInt .windows (reg t 0) env.name := reply.returned.1
  obtain ⟨v,test,out,same⟩ := test_name_windows (env := env) e reply.toPositioned _ code.low
  refine ⟨v,test,out,?_⟩
  intro ok
  rw [same];exact reply.returned.2 ok

end Quic.ShellUDP.Bind.ARM64.BindProof
