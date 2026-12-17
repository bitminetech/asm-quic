import Proofs.QuicShellSendARM64Payload
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.ARM64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}


theorem possible (os : OS) (p : Key) (u : State) : ∃ t, Reply os p u t := by
  exact ⟨{u with status := .Running, pc := if os = .linux then u.pc+4 else reg u 30},
    rfl,rfl,rfl,⟨fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩,fun _ _ => rfl,rfl,fun _ _ h => h⟩

structure Calling (os : OS) (p : Key) (s : State) (w : Input) (next : Nat)
    (port : Port) (q : Query) (t : State) : Prop where
  ready : Ready os p t port q
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  ctx : reg t 19 = p.arg
  here : reg t 20 = plus p.list next
  limit : reg t 21 = plus p.list (Send.stop w)
  aligned : next%8 = 0
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem Calling.after {port : Port} {q : Query} {next : Nat}
    (g : Geometry .send (profile os) p) (h : Calling os p s w next port q t)
    (native : port ≠ .adapter) (r : Reply os p t u) :
    LoopState os p s w next (Send.resume (profile os)) u := by
  have ready := h.ready
  rw [Ready,if_neg native] at ready
  dsimp only at ready
  have fr : MemoryFrame (transient os p) t.mem u.mem := by
    exact ⟨fun x no => r.outside x (fun hit => no ⟨hit.2.1,.inl hit.2.2⟩),
      congrFun r.perm,r.readable⟩
  have stable : Stable os p s u := ⟨MemoryFrame.trans h.broad (fr.weaken (fun _ hit => hit.1)),
    h.stored.extend g fr,r.live,r.sp.trans ready.2.1,(r.keep.1 _ (by decide) (by decide)).trans h.x18,
    fun j lo hi => (r.keep.2.1 j lo hi).trans (h.vec j lo hi),r.keep.2.2.trans h.tp⟩
  refine ⟨stable,?_,(r.keep.1 _ (by decide) (by decide)).trans h.ctx,
    (r.keep.1 _ (by decide) (by decide)).trans h.here,
    (r.keep.1 _ (by decide) (by decide)).trans h.limit,h.aligned⟩
  rw [r.pc]
  have pc := ready.2.2.2.1
  split <;> split at pc <;> first | exact pc | contradiction

theorem provider_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s) {q : Query} {next : Nat}
    (h : Prepared .linux p s w next 152 .kernel q u) :
    Send.Block (model .linux) p u q (Send.providerPlan p q .linuxArm) (LoopState .linux p s w next 156) := by
  intro cs ys post tail
  obtain ⟨hit,read⟩ := fetched (t := u) e h.broad e.program (fun _ => Or.inl) e.geometry.code
    ⟨38,by decide⟩ (.system false 0) (by rfl) h.pc
  obtain ⟨first,child,back⟩ := Loaded.gates e hit
  have ready : Ready .linux p u .kernel q := by
    refine ⟨h.live,h.sp,alignedFrame e.geometry,?_,h.destRead,h.dataRead,h.params⟩
    change u.pc+4 = plus p.entry 156
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have call : Calling .linux p s w next .kernel q u :=
    ⟨ready,h.broad,h.stored,h.ctx,h.here,h.limit,h.aligned,h.x18,h.vec,h.tp⟩
  refine Executes.invoke (eng := engine .linux p) (ev := some ⟨plus p.entry 152,4,[]⟩)
    (port := .kernel) (xs := ys) (fun eq => back (Option.some.inj eq)) ?_ ready (possible _ _ _) ?_
  · change advance .send (profile .linux) p u = _
    simp only [advance,h.live,first,child,Bool.false_eq_true,if_false,read,Option.bind_eq_bind,
      Option.bind_some]
    have obs : observe u (.system false 0) = ⟨plus p.entry 152,4,[]⟩ := by simp [observe,h.pc]
    rw [obs]
    rfl
  · exact fun t rep => tail t (Calling.after e.geometry call (by decide) rep)

end Quic.ShellUDP.ARM64.SendProof
