import Proofs.QuicShellBindX86Keep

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

theorem enterRecv_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (h : Positioned .linux p s u (if w.address.family = .ipv4 then 120 else 174) r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u
        (if w.address.family = .ipv4 then familyPlan p .linuxX86 else []) t ∧
      Positioned .linux p s t 174 r (some fd) := by
  split at h
  · rename_i eq
    obtain ⟨t,path,atPC⟩ := family_linux (env := env) e h input
    rw [if_pos eq] at atPC ⊢
    exact ⟨t,path,atPC⟩
  · rename_i eq
    rw [if_neg eq];exact ⟨u,.nil _,h⟩

theorem recv_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (h : Positioned .linux p s u (if w.address.family = .ipv4 then 120 else 174) r (some fd)) :
    let q := Query.provider (ShellBind.buffer .linux fd true)
    Block (model .linux) p u env q (one .linuxX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t 213 r (some fd) ∧ intAt t.mem (optPtr .linuxX86 p) = 4194304) := by
  intro q
  obtain ⟨v,route,hv⟩ := enterRecv_linux (env := env) e input h
  obtain ⟨x,store,hx,value⟩ := prime_recv_linux (env := env) e hv
  obtain ⟨a,run,pos,held,params⟩ := args_recv_linux (env := env) e hx value
  have plain : Plain q := .option _ _ _ _
  have call := kernelKeep e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := []) (route.append (store.append run)) call ?_ ?_
  · cases w.address.family <;> rfl
  · rintro t ⟨reply,kept⟩
    exact ⟨t,.nil _,reply.toPositioned,kept.trans held⟩

theorem send_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 213 r (some fd))
    (value : intAt u.mem (optPtr .linuxX86 p) = 4194304) :
    let q := Query.provider (ShellBind.buffer .linux fd false)
    Block (model .linux) p u env q (one .linuxX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .linux p s t 244 r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,_,params⟩ := args_send_linux (env := env) e h value
  have plain : Plain q := .option _ _ _ _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := []) run call rfl ?_
  exact fun t reply => ⟨t,.nil _,reply.toPositioned⟩

theorem enterRecv_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (h : Positioned .macos p s u (if w.address.family = .ipv4 then 224 else 276) r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u
        (if w.address.family = .ipv4 then familyPlan p .macosX86 else []) t ∧
      Positioned .macos p s t 276 r (some fd) := by
  split at h
  · rename_i eq
    obtain ⟨t,path,atPC⟩ := family_macos (env := env) e h input
    rw [if_pos eq] at atPC ⊢
    exact ⟨t,path,atPC⟩
  · rename_i eq
    rw [if_neg eq];exact ⟨u,.nil _,h⟩

theorem recv_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (h : Positioned .macos p s u (if w.address.family = .ipv4 then 224 else 276) r (some fd)) (fit : fd.toNat < 2^31) :
    let q := Query.provider (ShellBind.buffer .macos fd true)
    Block (model .macos) p u env q (one .macosX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t 313 r (some fd) ∧ intAt t.mem (optPtr .macosX86 p) = 4194304) := by
  intro q
  obtain ⟨v,route,hv⟩ := enterRecv_macos (env := env) e input h
  obtain ⟨x,store,hx,value⟩ := prime_recv_macos (env := env) e hv
  obtain ⟨a,run,pos,held,params⟩ := args_recv_macos (env := env) e hx fit value
  obtain ⟨b,stub,arrived⟩ := bridge_recv_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.buffer e.geometry (w := w) grants arrived
  refine Block.chain (zs := []) (route.append (store.append (run.append stub))) call ?_ ?_
  · cases w.address.family <;> rfl
  · rintro t ⟨reply,kept⟩
    exact ⟨t,.nil _,reply.toPositioned,kept⟩

theorem send_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 313 r (some fd)) (fit : fd.toNat < 2^31)
    (value : intAt u.mem (optPtr .macosX86 p) = 4194304) :
    let q := Query.provider (ShellBind.buffer .macos fd false)
    Block (model .macos) p u env q (one .macosX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .macos p s t 342 r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,_,params⟩ := args_send_macos (env := env) e h fit value
  have plain : Plain q := .option _ _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_send_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := []) (run.append stub) call rfl ?_
  exact fun t reply => ⟨t,.nil _,reply.toPositioned⟩

theorem enterRecv_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (h : Positioned .windows p s u (if w.address.family = .ipv4 then 196 else 252) r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
        (if w.address.family = .ipv4 then familyPlan p .windowsX86 else []) t ∧
      Positioned .windows p s t 252 r (some fd) := by
  split at h
  · rename_i eq
    obtain ⟨t,path,atPC⟩ := family_windows (env := env) e h input
    rw [if_pos eq] at atPC ⊢
    exact ⟨t,path,atPC⟩
  · rename_i eq
    rw [if_neg eq];exact ⟨u,.nil _,h⟩

theorem recv_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (h : Positioned .windows p s u (if w.address.family = .ipv4 then 196 else 252) r (some fd)) :
    let q := Query.provider (ShellBind.buffer .windows fd true)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 293 r (some fd) ∧ intAt t.mem (optPtr .windowsX86 p) = 4194304) := by
  intro q
  obtain ⟨v,route,hv⟩ := enterRecv_windows (env := env) e input h
  obtain ⟨x,store,hx,value⟩ := prime_recv_windows (env := env) e hv
  obtain ⟨a,run,pos,held,params⟩ := args_recv_windows (env := env) e hx value
  obtain ⟨b,stub,arrived⟩ := bridge_recv_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.buffer e.geometry (w := w) grants arrived
  refine Block.chain (zs := []) (route.append (store.append (run.append stub))) call ?_ ?_
  · cases w.address.family <;> rfl
  · rintro t ⟨reply,kept⟩
    exact ⟨t,.nil _,reply.toPositioned,kept⟩

theorem send_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 293 r (some fd))
    (value : intAt u.mem (optPtr .windowsX86 p) = 4194304) :
    let q := Query.provider (ShellBind.buffer .windows fd false)
    Block (model .windows) p u env q (one .windowsX86 p w.sockets.length w.address.family o q)
      (fun t => Positioned .windows p s t 326 r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,_,params⟩ := args_send_windows (env := env) e h value
  have plain : Plain q := .option _ _ _ _
  obtain ⟨b,stub,arrived⟩ := bridge_send_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := []) (run.append stub) call rfl ?_
  exact fun t reply => ⟨t,.nil _,reply.toPositioned⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
