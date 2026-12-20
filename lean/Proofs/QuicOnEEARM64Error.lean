import Proofs.QuicOnEEARM64GuardSites

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

structure ExitAt (a : Invocation os) (s : Arm64.State) (off : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 off
  sp : s.sp = a.b.fp os.profile
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def decodeErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+484,4,[]⟩,
   ⟨b.entry+488,4,[]⟩]

theorem decodeErrorScope (e : Loaded l a) : Scoped os.profile a.b (decodeErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem decodeError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 484) :
    ∃ t, Route engine os.profile a.b c ((decodeErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 306 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 484 := h.pc
  have r := at_inst484 e h.frame h.live p0
  let u := inst484 s
  have p1 : u.pc = a.b.entry + 488 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst488 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (decodeErrorLog a.b) s (inst488 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (decodeErrorScope e)
  have target : u.pc + 16 = a.b.entry + 504 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst488,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def alpnErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+492,4,[]⟩,
   ⟨b.entry+496,4,[]⟩]

theorem alpnErrorScope (e : Loaded l a) : Scoped os.profile a.b (alpnErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 492) :
    ∃ t, Route engine os.profile a.b c ((alpnErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 376 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 492 := h.pc
  have r := at_inst492 e h.frame h.live p0
  let u := inst492 s
  have p1 : u.pc = a.b.entry + 496 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst496 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (alpnErrorLog a.b) s (inst496 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (alpnErrorScope e)
  have target : u.pc + 8 = a.b.entry + 504 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst496,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def missingErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+500,4,[]⟩]

theorem missingErrorScope (e : Loaded l a) : Scoped os.profile a.b (missingErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem missingError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 500) :
    ∃ t, Route engine os.profile a.b c ((missingErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 365 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 500 := h.pc
  have r := at_inst500 e h.frame h.live p0
  let u := inst500 s
  have p1 : u.pc = a.b.entry + 504 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (missingErrorLog a.b) s u := by
    exact r
  have run := Route.block (c := c) path (missingErrorScope e)
  exact ⟨_,run,⟨h.frame,h.live,p1,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

end Quic.OnEE.ARM64
