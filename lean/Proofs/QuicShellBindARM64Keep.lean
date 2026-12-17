import Proofs.QuicShellBindARM64Options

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

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query} {j : Nat}

theorem kernelKeep {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env) (h : Positioned .linux p s t loc r d)
    (site : loc ∈ sites) (plain : Plain q) (dest : (transfer .linuxArm q).dest = .kernel)
    (link : (transfer .linuxArm q).resume = loc+4)
    (params : Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) q) :
    Block (model .linux) p t env q [trap p loc 4 q]
      (fun u => Resumed .linux p s u (loc+4) r d env q ∧
        intAt u.mem (optPtr (profile .linux) p) = intAt t.mem (optPtr (profile .linux) p)) := by
  obtain ⟨ready,parked⟩ := prepare e h dest link params
  obtain ⟨back,step⟩ := trapAt (env := env) e h site
  intro cs ys post tail
  refine Executes.invoke (eng := engine .linux p env) (ev := some ⟨plus p.entry loc,4,[]⟩)
    (port := .kernel) (xs := ys) back step ready
    (possible (os := .linux) plain grants t) ?_
  intro u rep
  have next := Reply.plain (env := env) (u := u) e.geometry parked plain rep
  refine tail u ⟨?_,optAfter e.geometry plain (env := env) rep⟩
  rw [← link]
  exact next

theorem Arrival.buffer (g : Geometry .bind (profile os) p)
    (grants : ShellBind.Allowed (platform (profile os)) w env)
    (h : Arrival os p s t r d env j (.provider (ShellBind.buffer os fd true))) :
    let q := Query.provider (ShellBind.buffer os fd true)
    Block (model os) p t env q [.native none (.api j) q]
      (fun u => Resumed os p s u (transfer (profile os) q).resume r d env q ∧
        intAt u.mem (optPtr (profile os) p) = 4194304) := by
  intro q qs ys post tail
  have plain : Plain q := .option _ _ _ _
  have value : intAt t.mem (optPtr (profile os) p) = 4194304 := by
    have ready := h.prepared
    simp only [Ready,ShellBind.buffer,Arguments,ArgWord] at ready
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨ptr,_,val⟩,_⟩ := ready
    rw [ptr] at val
    exact val
  refine Executes.invoke (eng := engine os p env) (ev := none) (port := .api j) (xs := ys)
    h.localPC h.dispatch h.prepared (possible (os := os) plain grants t) ?_
  intro u rep
  have reply : Reply os p env q t u := rep
  exact tail u ⟨Reply.plain g h.toParked plain reply,(optAfter g plain reply).trans value⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
