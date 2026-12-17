import Proofs.QuicShellCloseARM64Scalar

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


def spillOffset (os : OS) (j : Nat) := 8*j + 0

def cell (os : OS) (p : Key) (j : Nat) :=
  plus (p.frame (profile os)) (spillOffset os j)

def original (s : State) : Nat → Word
  | 0 => reg s 29
  | 1 => reg s 30
  | 2 => reg s 19
  | 3 => reg s 20
  | 4 => reg s 21
  | 5 => reg s 22
  | 6 => reg s 23
  | 7 => reg s 24
  | 8 => reg s 25
  | 9 => reg s 26
  | 10 => reg s 27
  | 11 => reg s 28
  | _ => 0

theorem spillFits (os : OS) (hj : i < 12) :
    spillOffset os i + 8 ≤ frameSize (profile os) := by
  cases os <;> simp only [spillOffset,profile,frameSize] <;> omega

theorem cellRoom (g : Geometry (profile os) p) (hi : i < 12) :
    inside (p.stack (profile os)) (cell os p i) 8 :=
  g.room _ _ (spillFits os hi) (by decide)

theorem cellNat (g : Geometry (profile os) p) (hi : i < 12)
    {j : Nat} (hj : j < 8) :
    (cell os p i + BitVec.ofNat 64 j).toNat =
    (p.frame (profile os)).toNat + spillOffset os i + j := by
  have fn := g.frame_nat
  have low := g.low
  have valid : (Region.mk (p.frame (profile os)) (frameSize (profile os))).Valid := by
    change (p.frame (profile os)).toNat + frameSize (profile os) ≤ 2^64
    omega
  have fit := spillFits os hi
  unfold cell plus
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
  exact offset_nat valid (d := spillOffset os i+j) (w := 1)
    (by change _ ≤ frameSize (profile os);omega) (by decide)

abbrev Before (os : OS) (p : Key) := MemoryFrame (p.stack (profile os)).Contains

structure Spills (os : OS) (p : Key) (s : State) (m : Memory) (n : Nat) : Prop where
  frame : Before os p s.mem m
  saved : ∀ j < n, m.read64 (cell os p j) = original s j

theorem Spills.start (os : OS) (p : Key) (s : State) : Spills os p s s.mem 0 :=
  ⟨MemoryFrame.refl _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Spills.push (g : Geometry (profile os) p) (h : Spills os p s m n)
    (hn : n < 12) {a v : Word} (addr : a = cell os p n) (value : v = original s n) :
    Spills os p s (m.write64 a v) (n+1) := by
  subst a v
  have room := cellRoom g hn
  refine ⟨MemoryFrame.trans h.frame (MemoryFrame.word _ _ _
    (fun _ hj => offset_in g.stackValid room hj)),?_⟩
  intro j hj
  by_cases eq : j = n
  · subst j;exact Quic.StreamCredit.ARM64.read64_write64 _ _ _
  have prev : j < n := by omega
  have f := MemoryFrame.word (allowed := fun x => ∃ b < 8, x = cell os p n + BitVec.ofNat 64 b)
    m (cell os p n) (original s n) (fun b hb => ⟨b,hb,rfl⟩)
  refine (MemoryFrame.read64 f _ ?_).trans (h.saved j prev)
  intro a ha hit
  obtain ⟨b,hb,same⟩ := hit
  have bad := congrArg BitVec.toNat same
  rw [cellNat g (show j < 12 by omega) ha,cellNat g hn hb] at bad
  cases os <;> simp only [spillOffset,profile,frameSize] at bad <;> omega

def Stored (os : OS) (p : Key) (s : State) (m : Memory) :=
  ∀ j < 12, m.read64 (cell os p j) = original s j

def transient (os : OS) (p : Key) (x : Address) :=
  area os p x ∨ p.context.Contains x

theorem Stored.extend (g : Geometry (profile os) p) (h : Stored os p s m)
    (f : MemoryFrame (transient os p) m z) : Stored os p s z := by
  intro j hj
  refine (MemoryFrame.read64 f _ ?_).trans (h j hj)
  intro a ha hit
  rcases hit with ⟨_,_,bad⟩ | ctx
  · rw [cellNat g hj ha] at bad
    cases os <;> simp only [spillOffset,profile,frameSize] at bad <;> simp at bad <;> omega
  · exact g.apart _ ctx (offset_in g.stackValid (cellRoom g hj) ha)

theorem contextCount (g : Geometry (profile os) p) :
    inside p.context (p.ctx+8) 8 :=
  inside_offset g.context (d := 8) (by change 8+8 ≤ p.extent;have := g.extent;omega) (by decide)

theorem countSame (g : Geometry (profile os) p) (f : Before os p m z) :
    z.read64 (p.ctx+8) = m.read64 (p.ctx+8) :=
  MemoryFrame.read64 f _ (fun _ hj => g.apart _ (offset_in g.context (contextCount g) hj))

def afterLoop : OS → Nat
  | .linux => 72
  | .macos => 68
  | .windows => 76

def dest (os : OS) (p : Key) (n : Nat) :=
  plus p.entry (if n = 0 then afterLoop os else 44)

structure Stable (os : OS) (p : Key) (s : State) (n : Nat) (t : State) : Prop where
  frame : MemoryFrame (p.changed (profile os) n) s.mem t.mem
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.status = .Running
  sp : t.sp = p.frame (profile os)
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0


structure LoopState (os : OS) (p : Key) (s : State) (n i k : Nat) (t : State) : Prop
    extends Stable os p s n t where
  pc : t.pc = dest os p k
  ctx : reg t 19 = p.ctx
  cursor : reg t 21 = p.slot i
  left : reg t 20 = BitVec.ofNat 64 k

theorem congrStep {ev obs : Event}
    (h : Segment (engine os p) p.ret t (.cpu obs :: es) u) (eq : obs = ev) :
    Segment (engine os p) p.ret t (.cpu ev :: es) u := eq ▸ h

end Quic.ShellClose.ARM64
