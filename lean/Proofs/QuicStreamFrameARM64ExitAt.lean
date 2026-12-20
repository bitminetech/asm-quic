import Proofs.QuicStreamFrameReport
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReportSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

theorem savedBounds (a : Invocation os) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame os.profile := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  have fs : frame os.profile = 224 := by cases os <;> rfl
  rw [fs]
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

structure ExitAt (a : Invocation os) (s : Arm64.State) (off : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 off
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

theorem Active.exitAt {off : Nat} (h : Active a s off) : ExitAt a s off :=
  ⟨h.frame,h.live,h.pc,h.sp,⟨h.vectors,h.platform⟩,⟨h.bank.value⟩⟩

def deferLog (b : Buffers) : List Event :=
  [⟨b.entry+468,4,[(.write,b.report,16)]⟩,
   ⟨b.entry+472,4,[]⟩,
   ⟨b.entry+476,4,[]⟩]

theorem deferScope (e : Loaded l a) : Scoped os.profile a.b (deferLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 468)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.report,16)) (show writes os.profile a.b (a.b.report) 16 from
        .inr (.inr (.inl (includes (Nat.le_refl 16))))))) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def reportLog (b : Buffers) : List Event :=
  [⟨b.entry+460,4,[(.write,b.report,16)]⟩,
   ⟨b.entry+464,4,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped os.profile a.b (reportLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.report,16)) (show writes os.profile a.b (a.b.report) 16 from
        .inr (.inr (.inl (includes (Nat.le_refl 16))))))) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def smallLog (b : Buffers) : List Event :=
  [⟨b.entry+480,4,[]⟩,
   ⟨b.entry+484,4,[]⟩]

theorem smallScope (e : Loaded l a) : Scoped os.profile a.b (smallLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def invalidLog (b : Buffers) : List Event :=
  [⟨b.entry+488,4,[]⟩]

theorem invalidScope (e : Loaded l a) : Scoped os.profile a.b (invalidLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.StreamFrame.ARM64
