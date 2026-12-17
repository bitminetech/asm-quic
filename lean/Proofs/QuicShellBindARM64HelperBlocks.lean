import Proofs.QuicShellBindARM64HelperTest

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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem mode_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 120 r (some fd)) (got : env.socket = some fd) :
    let q := Query.provider (.fcntl ⟨fd,4,4⟩)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t (if env.nonblock ≠ 0 then 444 else 164) r (some fd) ∧ t.mem.read64 (addr .macosArm p) = fd) := by
  intro q
  obtain ⟨b,pre,atCall,ptr,x,y,z⟩ := prep_mode (env := env) e h
  obtain ⟨v,edge,nested,ent⟩ := jump_mode (env := env) e atCall
    (grants.acquired _ got).1 ptr x y z
  have call := modeInvoke e grants nested ent
  refine Block.chain (zs := [cpu .bind .macosArm p 152 4 .none,cpu .bind .macosArm p 156 4 (.frame .read 120 8),cpu .bind .macosArm p 160 4 .none]) (pre.append edge) call rfl ?_
  rintro t ⟨pos,status,out,kept⟩
  obtain ⟨x,path,hx,same⟩ := check_mode_status (env := env) e pos status
  obtain ⟨y,last,hy,mem⟩ := check_mode_output (env := env) e hx env.nonblock (by rw [same];exact out)
  exact ⟨y,path.append last,hy,by rw [mem,same];exact kept⟩

theorem flag_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 164 r (some fd)) (got : env.socket = some fd)
    (saved : u.mem.read64 (addr .macosArm p) = fd) :
    let q := Query.provider (.fcntl ⟨fd,2,1⟩)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t (if env.cloexec ≠ 0 then 444 else 204) r (some fd)) := by
  intro q
  obtain ⟨b,pre,atCall,ptr,x,y,z⟩ := prep_flag (env := env) e h saved
  obtain ⟨v,edge,nested,ent⟩ := jump_flag (env := env) e atCall
    (grants.acquired _ got).1 ptr x y z
  have call := flagInvoke e grants nested ent
  refine Block.chain (zs := [cpu .bind .macosArm p 192 4 .none,cpu .bind .macosArm p 196 4 (.frame .read 120 8),cpu .bind .macosArm p 200 4 .none]) (pre.append edge) call rfl ?_
  rintro t ⟨pos,status,out⟩
  obtain ⟨x,path,hx,same⟩ := check_flag_status (env := env) e pos status
  obtain ⟨y,last,hy,mem⟩ := check_flag_output (env := env) e hx env.cloexec (by rw [same];exact out)
  exact ⟨y,path.append last,hy⟩

theorem startup_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 80 r none) :
    let q := winQuery .startup 0
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t (if env.startup ≠ 0 then 448 else 88) r none) := by
  intro q
  obtain ⟨v,edge,nested,ent⟩ := jump_startup (env := env) e h
  have call := startupInvoke e grants nested ent
  refine Block.chain (zs := [cpu .bind .windowsArm p 84 4 .none]) edge call rfl ?_
  rintro t ⟨pos,result⟩
  have low : (reg t 0).setWidth 32 = env.startup := by
    rw [result];simp [BitVec.zeroExtend]
  obtain ⟨u,path,last,_⟩ := test_startup_windows (env := env) e pos _ low
  exact ⟨u,path,last⟩

theorem reset_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 168 r (some fd)) (got : env.socket = some fd) :
    let q := winQuery .reset fd
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 184 r (some fd)) := by
  intro q
  obtain ⟨b,pre,atCall,ptr,x⟩ := prep_reset (env := env) e h
  obtain ⟨v,edge,nested,ent⟩ := jump_reset (env := env) e atCall
    (grants.acquired _ got).1 ptr x
  have call := resetInvoke e grants nested ent
  refine Block.chain (zs := []) (pre.append edge) call rfl ?_
  exact fun t reply => ⟨t,.nil _,reply⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
