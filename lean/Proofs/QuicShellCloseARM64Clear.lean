import Proofs.QuicShellCloseARM64Head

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


structure Cleared (os : OS) (p : Key) (s u : State) (n : Nat) (t : State) : Prop where
  frame : MemoryFrame (p.changed (profile os) n) s.mem t.mem
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  reset : t.mem.read64 (p.ctx+8) = 0
  kept : (model os).Keeps p n u t

theorem clearCount (g : Geometry (profile os) p) (hn : n ≤ 4)
    (h : Stable os p s n u)
    (eq : t.mem = u.mem.write64 (p.ctx+8) 0) : Cleared os p s u n t := by
  have count : MemoryFrame (Region.mk (p.ctx+8) 8).Contains u.mem t.mem := by
    rw [eq]
    apply MemoryFrame.word
    exact fun _ hk => offset_in (show (Region.mk (p.ctx+8) 8).Valid from
      Nat.le_trans (contextCount g).2 g.context)
      (show inside (Region.mk (p.ctx+8) 8) (p.ctx+8) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hk
  have insideCtx (x : Address) (hx : (Region.mk (p.ctx+8) 8).Contains x) :
      p.context.Contains x :=
    ⟨Nat.le_trans (contextCount g).1 hx.1,Nat.lt_of_lt_of_le hx.2 (contextCount g).2⟩
  refine ⟨MemoryFrame.trans h.frame (MemoryFrame.weaken count (fun _ hx => .inr (.inl hx))),
    MemoryFrame.trans h.broad (MemoryFrame.weaken count (fun x hx => .inr (insideCtx x hx))),
    Stored.extend g h.stored (MemoryFrame.weaken count (fun x hx => .inr (insideCtx x hx))),?_,
    wordsKeep g hn (MemoryFrame.weaken count (fun _ hx => .inr (.inl hx)))⟩
  rw [eq];exact Quic.StreamCredit.ARM64.read64_write64 _ _ _

theorem Cleared.grant (e : Loaded os l p s) (c : Cleared os p s u n t)
    {j : Nat} (hj : j < 12) {a : Address} (addr : a = cell os p j) :
    t.mem.canRead a 8 = true := by
  rw [addr]
  exact c.broad.readable _ _ (e.stackRead _ _ (cellRoom e.geometry hj))

theorem restored (s t : State)
    (r18 : reg t 18 = reg s 18)
    (r19 : reg t 19 = reg s 19)
    (r20 : reg t 20 = reg s 20)
    (r21 : reg t 21 = reg s 21)
    (r22 : reg t 22 = reg s 22)
    (r23 : reg t 23 = reg s 23)
    (r24 : reg t 24 = reg s 24)
    (r25 : reg t 25 = reg s 25)
    (r26 : reg t 26 = reg s 26)
    (r27 : reg t 27 = reg s 27)
    (r28 : reg t 28 = reg s 28)
    (r29 : reg t 29 = reg s 29)
    (j : BitVec 5) (lo : 18 ≤ j.toNat) (hi : j.toNat < 30) :
    reg t j = reg s j := by
  have vals : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 := by bv_omega
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Quic.ShellClose.ARM64
