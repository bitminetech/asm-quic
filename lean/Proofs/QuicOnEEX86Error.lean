import Proofs.QuicOnEEX86GuardSites

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

structure ExitAt (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 off
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def decodeErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+548,5,[]⟩,
   ⟨b.entry+553,2,[]⟩]

theorem decodeErrorScope (e : Loaded l a) : Scoped os.profile a.b (decodeErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 548)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 553)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem decodeError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 548) :
    ∃ t, Route engine os.profile a.b c ((decodeErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 306 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 548 := h.pc
  have r := at_inst548 e h.frame h.live p0
  let u := inst548 s
  have p1 : u.rip = a.b.entry + 553 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst553 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (decodeErrorLog a.b) s (inst553 u) := by
    simpa [observe,decodeErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (decodeErrorScope e)
  have target : u.rip + 2 + 12 = a.b.entry + 567 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+567) = true :=
    (e.executable _ (e.geometry.site (d := 567) (by rw [size os];decide))).2
  rw [inst553,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def alpnErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+555,5,[]⟩,
   ⟨b.entry+560,2,[]⟩]

theorem alpnErrorScope (e : Loaded l a) : Scoped os.profile a.b (alpnErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 555)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 560)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 555) :
    ∃ t, Route engine os.profile a.b c ((alpnErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 376 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 555 := h.pc
  have r := at_inst555 e h.frame h.live p0
  let u := inst555 s
  have p1 : u.rip = a.b.entry + 560 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst560 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (alpnErrorLog a.b) s (inst560 u) := by
    simpa [observe,alpnErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (alpnErrorScope e)
  have target : u.rip + 2 + 5 = a.b.entry + 567 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+567) = true :=
    (e.executable _ (e.geometry.site (d := 567) (by rw [size os];decide))).2
  rw [inst560,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def missingErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+562,5,[]⟩]

theorem missingErrorScope (e : Loaded l a) : Scoped os.profile a.b (missingErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 562)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem missingError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 562) :
    ∃ t, Route engine os.profile a.b c ((missingErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 365 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 562 := h.pc
  have r := at_inst562 e h.frame h.live p0
  let u := inst562 s
  have p1 : u.rip = a.b.entry + 567 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (missingErrorLog a.b) s u := by
    simpa [observe,missingErrorLog,p0] using r
  have run := Route.block (c := c) path (missingErrorScope e)
  exact ⟨_,run,⟨h.frame,h.live,p1,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

end Quic.OnEE.X86_64
