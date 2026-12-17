import Proofs.QuicShellBindARM64Possible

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
open Quic.ShellSockaddr (Family)
variable {r : Report} {d : Option Word} {loc : Nat} {f : Family}

theorem nameSafe (g : Geometry .bind (profile os) p) (x : Word)
    (h : supplied (profile os) p (.provider (.name fd f 32)) x) :
    transient os p x := by
  apply outputTransient g
  rcases h with src|⟨i,hi,eq⟩
  · exact .inl src
  · exact .inr ⟨i,by omega,eq⟩

theorem Arrival.name (g : Geometry .bind (profile os) p)
    (h : Arrival os p s t r d env 3 (.provider (.name fd f 32))) :
    Block (model os) p t env (.provider (.name fd f 32))
      [.native none (.api 3) (.provider (.name fd f 32))]
      (fun u => Resumed os p s u (transfer (profile os) (.provider (.name fd f 32))).resume r d env
        (.provider (.name fd f 32))) := by
  intro qs ys post tail
  refine Executes.invoke (eng := engine os p env) (ev := none) (port := .api 3) (xs := ys)
    h.localPC h.dispatch h.prepared (namePossible (env := env) os p t fd f) ?_
  exact fun u rep => tail u (Reply.after (env := env) g h.toParked (nameSafe g) rep)

theorem kernelName {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s t loc r d)
    (site : loc ∈ sites) (dest : (transfer .linuxArm (.provider (.name fd f 32))).dest = .kernel)
    (link : (transfer .linuxArm (.provider (.name fd f 32))).resume = loc+4)
    (params : Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.name fd f 32))) :
    Block (model .linux) p t env (.provider (.name fd f 32)) [trap p loc 4 (.provider (.name fd f 32))]
      (fun u => Resumed .linux p s u (loc+4) r d env (.provider (.name fd f 32))) := by
  obtain ⟨ready,parked⟩ := prepare e h dest link params
  obtain ⟨back,step⟩ := trapAt (env := env) e h site
  intro cs ys post tail
  refine Executes.invoke (eng := engine .linux p env) (ev := some ⟨plus p.entry loc,4,[]⟩)
    (port := .kernel) (xs := ys) back step ready
    (namePossible (env := env) .linux p t fd f) ?_
  intro u rep
  have next := Reply.after (env := env) (u := u) e.geometry parked (nameSafe e.geometry) rep
  apply tail
  rw [← link]
  exact next


end Quic.ShellUDP.Bind.ARM64.BindProof
