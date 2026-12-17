import Proofs.QuicShellReceiveX86Scalar
import Proofs.QuicDerIntGetX86_64Memory

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86



variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false


theorem platform_profile (os : OS) : platform (profile os) = os := by cases os <;> rfl

theorem alignedFrame (g : Geometry .receive (profile os) p) :
    (p.frame .receive (profile os)).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 8 := by
    cases os <;> exact g.align
  cases os <;> simp only [profile,Quic.ShellAddress.X86_64.profile,frameSize,image] at lo ⊢ <;> omega

def spillOffset (os : OS) (j : Nat) := frameSize .receive (profile os) - 8*(j+1)

def cell (os : OS) (p : Key) (j : Nat) :=
  plus (p.frame .receive (profile os)) (spillOffset os j)

def original (s : Cpu) : Nat → Word
  | 0 => s.regs.rbx
  | 1 => s.regs.rbp
  | 2 => s.regs.r12
  | 3 => s.regs.r13
  | 4 => s.regs.r14
  | 5 => s.regs.r15
  | _ => 0

theorem spillFits (os : OS) (hj : i < 6) :
    spillOffset os i + 8 ≤ frameSize .receive (profile os) := by
  cases os <;> simp only [spillOffset,profile,Quic.ShellAddress.X86_64.profile,frameSize,image] <;> omega

theorem cellRoom (g : Geometry .receive (profile os) p) (hi : i < 6) :
    inside (p.stack .receive (profile os)) (cell os p i) 8 :=
  g.room _ _ (spillFits os hi) (by decide)

theorem cellNat (g : Geometry .receive (profile os) p) (hi : i < 6)
    {j : Nat} (hj : j < 8) :
    (cell os p i + BitVec.ofNat 64 j).toNat =
    (p.frame .receive (profile os)).toNat + spillOffset os i + j := by
  have fn := g.frame_nat
  have low := g.low
  have valid : (Region.mk (p.frame .receive (profile os)) (frameSize .receive (profile os))).Valid := by
    change (p.frame .receive (profile os)).toNat + frameSize .receive (profile os) ≤ 2^64
    omega
  have fit := spillFits os hi
  unfold cell plus
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
  exact offset_nat valid (d := spillOffset os i+j) (w := 1)
    (by change _ ≤ frameSize .receive (profile os);omega) (by decide)

abbrev Before (os : OS) (p : Key) := MemoryFrame (p.stack .receive (profile os)).Contains

structure Spills (os : OS) (p : Key) (s : Cpu) (m : Mem) (n : Nat) : Prop where
  frame : Before os p s.mem m
  saved : ∀ j < n, m.readSize .q (cell os p j) = original s j

theorem Spills.start (os : OS) (p : Key) (s : Cpu) : Spills os p s s.mem 0 :=
  ⟨MemoryFrame.refl _ _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Spills.push (g : Geometry .receive (profile os) p) (h : Spills os p s m n)
    (hn : n < 6) {a v : Word} (addr : a = cell os p n) (value : v = original s n) :
    Spills os p s (m.writeSize .q a v) (n+1) := by
  subst a v
  have room := cellRoom g hn
  refine ⟨MemoryFrame.trans h.frame (MemoryFrame.word _ _ _
    (fun _ hj => offset_in g.stackValid room hj)),?_⟩
  intro j hj
  by_cases eq : j = n
  · subst j;exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
  have prev : j < n := by omega
  have f := MemoryFrame.word (allowed := fun x => ∃ b < 8, x = cell os p n + BitVec.ofNat 64 b)
    m (cell os p n) (original s n) (fun b hb => ⟨b,hb,rfl⟩)
  refine (MemoryFrame.read64 f _ ?_).trans (h.saved j prev)
  intro a ha hit
  obtain ⟨b,hb,same⟩ := hit
  have bad := congrArg BitVec.toNat same
  rw [cellNat g (show j < 6 by omega) ha,cellNat g hn hb] at bad
  cases os <;> simp only [spillOffset,profile,Quic.ShellAddress.X86_64.profile,frameSize,image] at bad <;> omega

def Stored (os : OS) (p : Key) (s : Cpu) (m : Mem) :=
  ∀ j < 6, m.readSize .q (cell os p j) = original s j

def transient (os : OS) (p : Key) (x : Address) :=
  ((p.stack .receive (profile os)).Contains x ∧
    x.toNat < (p.frame .receive (profile os)).toNat + (frameSize .receive (profile os)-48))

theorem Stored.extend (g : Geometry .receive (profile os) p) (h : Stored os p s m)
    (f : MemoryFrame (transient os p) m z) : Stored os p s z := by
  intro j hj
  refine (MemoryFrame.read64 f _ ?_).trans (h j hj)
  intro a ha hit
  rcases hit with ⟨_,bad⟩
  · rw [cellNat g hj ha] at bad
    cases os <;> simp only [spillOffset,profile,Quic.ShellAddress.X86_64.profile,frameSize,image] at bad <;> omega

structure Stable (os : OS) (p : Key) (s : Cpu) (t : Cpu) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.ms = none
  sp : t.regs.rsp = p.frame .receive (profile os)
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0


theorem congrStep {ev obs : Event}
    (h : Segment (engine os p env) p.ret t (.cpu obs :: es) u) (eq : obs = ev) :
    Segment (engine os p env) p.ret t (.cpu ev :: es) u := eq ▸ h

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
