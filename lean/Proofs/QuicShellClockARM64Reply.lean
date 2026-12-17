import Proofs.QuicShellClockARM64Possible

import Proofs.QuicShellClockRegion

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model Ready Reply area destination)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

variable {port : Port} {q : Query} {ans : Answer}

theorem scratchArea (g : Geometry .clock (profile os) p) {x : Word} (h : area os p x) :
    transient os p x := by
  refine .inl ⟨h.2.1,?_⟩
  exact .inl h.2.2

theorem transientFrame (h : MemoryFrame (transient os p) m z) : Frame os p m z :=
  MemoryFrame.weaken h (fun _ hit => hit.imp_left And.left)

theorem replyFrame (r : Reply os p s port ans t) :
    MemoryFrame (fun x => area os p x ∨ Clock.touched (destination os s port) ans x)
      s.mem t.mem :=
  ⟨fun x no => r.outside x (fun h => no (.inl h)) (fun h => no (.inr h)),
    congrFun r.perm,r.readable⟩

structure Calling (os : OS) (p : Key) (s t : State) (port : Port) (q : Query) : Prop where
  direct : port ≠ .counter
  ready : Ready os p t port q
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  arg : reg t 19 = p.arg
  error : os ≠ .linux → reg t 20 = 9
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem Calling.after (g : Geometry .clock (profile os) p)
    (h : Calling os p s t port q) (r : Reply os p t port ans u)
    (buffer : ∀ x, (destination os t port).Contains x → transient os p x) :
    Active os p s u ∧ u.pc = plus p.entry (Clock.resume (profile os) q) := by
  have ready := h.ready
  rw [Ready,if_neg h.direct] at ready
  have fr : MemoryFrame (transient os p) t.mem u.mem :=
    MemoryFrame.weaken (replyFrame r) (fun x hit => hit.elim (scratchArea g)
      (fun yes => buffer x (Clock.touchedInside r.written yes)))
  have saved := Stored.extend g h.stored fr
  have broad := MemoryFrame.trans h.broad (transientFrame fr)
  obtain ⟨_,sp,_,ret,_,_⟩ := ready
  refine ⟨⟨⟨broad,saved,r.live,r.sp.trans sp,?_,?_,r.keep.2.2.trans h.tp⟩,?_,?_⟩,?_⟩
  · exact (r.keep.1 18 (by decide) (by decide)).trans h.x18
  · intro i lo hi
    exact (r.keep.2.1 i lo hi).trans (h.vec _ lo hi)
  · exact (r.keep.1 19 (by decide) (by decide)).trans h.arg
  · intro ne
    exact (r.keep.1 20 (by decide) (by decide)).trans (h.error ne)
  · rw [r.pc]
    split <;> rename_i cond <;> simpa only [cond,↓reduceIte] using ret

end Quic.ShellTime.ARM64
