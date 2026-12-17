import Proofs.QuicShellBindARM64Draft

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
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

theorem areaSafe (os : OS) (p : Key) (x : Address) (h : area os p x) :
    transient os p x := by
  exact ⟨h.2.1,.inl h.2.2⟩

structure Parked (os : OS) (p : Key) (s t : State) (r : Report) (d : Option Word) (q : Query) : Prop
    extends Kept os p s t r d where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  sp : t.sp = p.frame .bind (profile os)
  link : (if os = .linux then t.pc+4 else reg t 30) = resume (profile os) p q
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

structure Resumed (os : OS) (p : Key) (s t : State) (loc : Nat) (r : Report)
    (d : Option Word) (env : Replies) (q : Query) : Prop
    extends Positioned os p s t loc r d where
  returned : Returned (profile os) p env (reg t 0) t.mem.read8
    (familyWord os t.mem) (t.mem.readSized .W32 false) q

theorem Reply.after (g : Geometry .bind (profile os) p) (h : Parked os p s t r d q)
    (safe : ∀ x, supplied (profile os) p q x → transient os p x)
    (a : Reply os p env q t u) :
    Resumed os p s u (transfer (profile os) q).resume r d env q := by
  have fr : MemoryFrame (transient os p) t.mem u.mem := by
    exact ⟨fun x no => a.outside x (fun hit => no (hit.elim (areaSafe _ _ x) (safe x))),congrFun a.perm,a.readable⟩
  have stack : Before os p t.mem u.mem := MemoryFrame.weaken fr (fun _ hit => hit.1)
  have broad : Frame os p s.mem u.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken stack (fun _ => Or.inl))
  have stable : Stable os p s u := ⟨broad,h.stored.extend g fr,a.live,a.sp.trans h.sp,
    (a.keep.1 _ (by decide) (by decide)).trans h.x18,
    fun j lo hi => (a.keep.2.1 j lo hi).trans (h.vec j lo hi),a.keep.2.2.trans h.tp⟩
  exact ⟨⟨stable,⟨(a.keep.1 _ (by decide) (by decide)).trans h.ctx,
    (a.keep.1 _ (by decide) (by decide)).trans h.input,
    (a.keep.1 _ (by decide) (by decide)).trans h.output,
    fun fd hd => (a.keep.1 _ (by decide) (by decide)).trans (h.handle fd hd),
    Draft.stack g h.draft stack⟩,a.pc.trans h.link⟩,a.returned⟩

theorem Reply.plain (g : Geometry .bind (profile os) p) (h : Parked os p s t r d q)
    (plain : Plain q) (answer : Reply os p env q t u) :
    Resumed os p s u (transfer (profile os) q).resume r d env q :=
  Reply.after g h (fun x hit => False.elim (plain.noWrites _ _ x hit)) answer

end Quic.ShellUDP.Bind.ARM64.BindProof
