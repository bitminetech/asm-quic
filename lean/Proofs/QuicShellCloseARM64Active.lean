import Proofs.QuicWinsockARM64Native
import Proofs.QuicShellCloseARM64Finish

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false


structure Active (os : OS) (p : Key) (s : State) (n i k : Nat) (t : State) : Prop
    extends Stable os p s n t where
  ctx : reg t 19 = p.ctx
  cursor : reg t 21 = p.slot i
  left : reg t 20 = BitVec.ofNat 64 k

theorem LoopState.active (h : LoopState os p s n i k t) : Active os p s n i k t :=
  ⟨h.toStable,h.ctx,h.cursor,h.left⟩

def replyOffset (os : OS) (q : Request) :=
  if os = .linux then 56 else resumeOffset q

structure Calling (os : OS) (p : Key) (u t : State) (q : Request) (trap : Option Event) : Prop where
  localPC : t.pc ≠ p.ret
  gate : advance (profile os) p t = some (.native trap q)
  ready : Ready os p t q
  scratch : MemoryFrame (area os p) u.mem t.mem
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 22 → reg t j = reg u j
  vec : t.vregs = u.vregs
  tp : t.tpidrEl0 = u.tpidrEl0

theorem resumeCall {v : Word} {q : Request} {trap : Option Event} {r : State}
    (g : Geometry (profile os) p) (h : Active os p s n i k u)
    (c : Calling os p u t q trap) (rep : Reply os p t v r) :
    Active os p s n i k r ∧ Before os p u.mem r.mem ∧
    r.pc = plus p.entry (replyOffset os q) := by
  have scratch : MemoryFrame (area os p) u.mem r.mem :=
    MemoryFrame.trans c.scratch ⟨rep.outside,fun x => congrFun rep.perm x,rep.readable⟩
  have fr : Before os p u.mem r.mem := MemoryFrame.weaken scratch (fun _ hx => hx.2.1)
  have saved := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ => Or.inl))
  have broad : Frame os p s.mem r.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ => Or.inl))
  have frame : MemoryFrame (p.changed (profile os) n) s.mem r.mem :=
    MemoryFrame.trans h.frame (MemoryFrame.weaken fr (fun _ hx => .inl (.inl hx)))
  have keep (j : BitVec 5) (lo : 18 ≤ j.toNat) (hi : j.toNat < 22) :
      reg r j = reg u j := (rep.keep.1 j lo (by omega)).trans (c.regs j lo hi)
  refine ⟨⟨⟨frame,broad,saved,rep.live,rep.sp.trans c.ready.2.1,
    (keep 18 (by decide) (by decide)).trans h.x18,?_,
    rep.keep.2.2.trans (c.tp.trans h.tp)⟩,(keep 19 (by decide) (by decide)).trans h.ctx,
    (keep 21 (by decide) (by decide)).trans h.cursor,(keep 20 (by decide) (by decide)).trans h.left⟩,
    fr,?_⟩
  · intro j lo hi
    refine (rep.keep.2.1 j lo hi).trans ?_
    rw [c.vec];exact h.vec j lo hi
  · have atCall := c.ready.2.2.2.1
    rw [rep.pc]
    by_cases h : os = .linux
    · rw [if_pos h] at atCall
      simp [replyOffset,h,atCall.1,plus,BitVec.add_assoc]
    · simpa [h,replyOffset] using atCall

theorem slotRoom (g : Geometry (profile os) p) (hi : i < 4) :
    inside p.context (p.slot i) 8 :=
  inside_offset g.context (d := 16+40*i) (by change _ ≤ p.extent;have := g.extent;omega) (by decide)

theorem slotNext (p : Key) (i : Nat) : p.slot i+40 = p.slot (i+1) := by
  unfold Key.slot plus
  rw [BitVec.add_assoc,show (40 : Word) = BitVec.ofNat 64 40 from rfl,
    ← BitVec.ofNat_add,show 16+40*i+40 = 16+40*(i+1) by omega]

end Quic.ShellClose.ARM64
