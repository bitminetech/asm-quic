import Proofs.QuicStreamFrameReport
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ReportSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

theorem savedBounds (a : Invocation os) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame os.profile := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  have fs : frame os.profile = 184 := by cases os <;> rfl
  rw [fs]
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

structure ExitAt (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 off
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

theorem Active.exitAt {off : Nat} (h : Active a s off) : ExitAt a s off :=
  ⟨h.frame,h.live,h.pc,h.sp,h.ambient,⟨h.bank.value⟩⟩

def deferLog (b : Buffers) : List Event :=
  [⟨b.entry+479,2,[]⟩,
   ⟨b.entry+481,2,[]⟩]

theorem deferScope (e : Loaded l a) : Scoped os.profile a.b (deferLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 479)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 481)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def reportLog (b : Buffers) : List Event :=
  [⟨b.entry+483,3,[(.write,b.report,8)]⟩,
   ⟨b.entry+486,4,[(.write,b.report+8,8)]⟩,
   ⟨b.entry+490,2,[]⟩,
   ⟨b.entry+492,2,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped os.profile a.b (reportLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 483)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.report,8)) (show writes os.profile a.b (a.b.report) 8 from
        .inr (.inr (.inl g.firstCount))))) ?_
  refine Scoped.cons (g.observed (d := 486)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.report+8,8)) (show writes os.profile a.b (a.b.report+8) 8 from
        .inr (.inr (.inl g.lastCount))))) ?_
  refine Scoped.cons (g.observed (d := 490)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def smallLog (b : Buffers) : List Event :=
  [⟨b.entry+494,5,[]⟩,
   ⟨b.entry+499,2,[]⟩]

theorem smallScope (e : Loaded l a) : Scoped os.profile a.b (smallLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 494)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 499)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def invalidLog (b : Buffers) : List Event :=
  [⟨b.entry+501,5,[]⟩]

theorem invalidScope (e : Loaded l a) : Scoped os.profile a.b (invalidLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 501)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.StreamFrame.X86_64
