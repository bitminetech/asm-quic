import Proofs.QuicShellCloseX86Head

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false


structure Cleared (os : OS) (p : Key) (s u : Cpu) (n : Nat) (t : Cpu) : Prop where
  frame : MemoryFrame (p.changed (profile os) n) s.mem t.mem
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  reset : t.mem.readSize .q (p.ctx+8) = 0
  kept : (model os).Keeps p n u t

theorem clearCount (g : Geometry (profile os) p) (hn : n ≤ 4)
    (h : Stable os p s n u)
    (eq : t.mem = u.mem.writeSize .q (p.ctx+8) 0) : Cleared os p s u n t := by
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
  rw [eq];exact Quic.DerIntGet.X86_64.readWordWrite _ _ _

theorem savedReturn (e : Loaded os l p s) (fr : Frame os p s.mem t.mem) :
    t.mem.readSize .q p.sp = p.ret := by
  have room : inside (p.saved (profile os)) p.sp 8 := by
    cases os <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine (MemoryFrame.read64 fr _ ?_).trans e.ret
  intro _ hi hit
  have out := e.geometry.protectedReturn _ (offset_in e.geometry.high room hi)
  exact hit.elim out.1 out.2.1

end Quic.ShellClose.X86_64
