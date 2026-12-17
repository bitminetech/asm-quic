import Proofs.QuicWinsockARM64Startup
import Proofs.QuicWinsockARM64Reset
import Proofs.QuicShellFcntlARM64Equal
import Proofs.QuicShellBindARM64Linux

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

structure Nested (os : OS) (p : Key) (s t : State) (r : Report) (d : Option Word)
    (target back : Word) : Prop extends Kept os p s t r d where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.status = .Running
  sp : t.sp = nestedSP (profile os) p
  pc : t.pc = target
  ret : reg t 30 = back
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem staticOf (f : Frame os p m z) : Static (profile os) p m z := by
  refine ⟨funext f.perm,?_⟩
  intro x no
  exact f.outside x (fun hit => no (hit.imp_left Or.inl))

theorem Nested.restore (g : Geometry .bind (profile os) p)
    (h : Nested os p s u r d target back)
    (abi : ABI u t) (frame : MemoryFrame (transient os p) u.mem t.mem)
    (cont : back = plus p.entry off) : Positioned os p s t off r d := by
  have stack : Before os p u.mem t.mem := MemoryFrame.weaken frame (fun _ hit => hit.1)
  have wide : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken frame (fun _ hit => .inl hit.1))
  obtain ⟨live,pc,sp,_,keep,v,tp⟩ := abi
  have top : u.sp = p.frame .bind (profile os) := by
    rw [h.sp];cases os <;> exact BitVec.sub_zero _
  have stable : Stable os p s t := ⟨wide,h.stored.extend g frame,live,sp.trans top,
    (keep 18 (by decide) (by decide)).trans h.x18,fun j a b => (v j a b).trans (h.vec j a b),tp.trans h.tp⟩
  exact ⟨stable,⟨(keep 19 (by decide) (by decide)).trans h.ctx,
    (keep 20 (by decide) (by decide)).trans h.input,(keep 21 (by decide) (by decide)).trans h.output,
    fun x hx => (keep 22 (by decide) (by decide)).trans (h.handle x hx),
    Draft.stack g h.draft stack⟩,pc.trans (h.ret.trans cont)⟩

theorem nestedRoom {small big : Region} (valid : small.Valid) (pos : 0 < small.size)
    (sub : ∀ x, small.Contains x → big.Contains x) {v : Address}
    (hit : inside small v n) : inside big v n := by
  have lo := sub small.base ⟨Nat.le_refl _,by omega⟩
  have top : (plus small.base (small.size-1)).toNat = small.base.toNat + (small.size-1) :=
    offset_nat valid (w := 1) (by omega) (by decide)
  have hi := sub (plus small.base (small.size-1)) ⟨by rw [top];omega,by rw [top];omega⟩
  unfold Region.Contains at lo hi
  rw [top] at hi
  unfold inside at *
  omega

end Quic.ShellUDP.Bind.ARM64.BindProof
