import Proofs.QuicOnClientHelloX86GuardSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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
  [⟨b.entry+2464,5,[]⟩,
   ⟨b.entry+2469,2,[]⟩]

theorem decodeErrorScope (e : Loaded l a) : Scoped os.profile a.b (decodeErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2469)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem decodeError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2464) :
    ∃ t, Route engine os.profile a.b c ((decodeErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 306 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2464 := h.pc
  have r := at_inst2464 e h.frame h.live p0
  let u := inst2464 s
  have p1 : u.rip = a.b.entry + 2469 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2469 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (decodeErrorLog a.b) s (inst2469 u) := by
    simpa [observe,decodeErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (decodeErrorScope e)
  have target : u.rip + 2 + 40 = a.b.entry + 2511 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true :=
    (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
  rw [inst2469,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def illegalErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2471,5,[]⟩,
   ⟨b.entry+2476,2,[]⟩]

theorem illegalErrorScope (e : Loaded l a) : Scoped os.profile a.b (illegalErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2471)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem illegalError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2471) :
    ∃ t, Route engine os.profile a.b c ((illegalErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 303 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2471 := h.pc
  have r := at_inst2471 e h.frame h.live p0
  let u := inst2471 s
  have p1 : u.rip = a.b.entry + 2476 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2476 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (illegalErrorLog a.b) s (inst2476 u) := by
    simpa [observe,illegalErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (illegalErrorScope e)
  have target : u.rip + 2 + 33 = a.b.entry + 2511 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true :=
    (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
  rw [inst2476,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def versionErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2478,5,[]⟩,
   ⟨b.entry+2483,2,[]⟩]

theorem versionErrorScope (e : Loaded l a) : Scoped os.profile a.b (versionErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2478)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2483)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2478) :
    ∃ t, Route engine os.profile a.b c ((versionErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 326 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2478 := h.pc
  have r := at_inst2478 e h.frame h.live p0
  let u := inst2478 s
  have p1 : u.rip = a.b.entry + 2483 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2483 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (versionErrorLog a.b) s (inst2483 u) := by
    simpa [observe,versionErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (versionErrorScope e)
  have target : u.rip + 2 + 26 = a.b.entry + 2511 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true :=
    (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
  rw [inst2483,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def handshakeErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2485,5,[]⟩,
   ⟨b.entry+2490,2,[]⟩]

theorem handshakeErrorScope (e : Loaded l a) : Scoped os.profile a.b (handshakeErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2485)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2490)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem handshakeError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2485) :
    ∃ t, Route engine os.profile a.b c ((handshakeErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 296 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2485 := h.pc
  have r := at_inst2485 e h.frame h.live p0
  let u := inst2485 s
  have p1 : u.rip = a.b.entry + 2490 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2490 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (handshakeErrorLog a.b) s (inst2490 u) := by
    simpa [observe,handshakeErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (handshakeErrorScope e)
  have target : u.rip + 2 + 19 = a.b.entry + 2511 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true :=
    (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
  rw [inst2490,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def alpnErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2492,5,[]⟩,
   ⟨b.entry+2497,2,[]⟩]

theorem alpnErrorScope (e : Loaded l a) : Scoped os.profile a.b (alpnErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2497)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2492) :
    ∃ t, Route engine os.profile a.b c ((alpnErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 376 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2492 := h.pc
  have r := at_inst2492 e h.frame h.live p0
  let u := inst2492 s
  have p1 : u.rip = a.b.entry + 2497 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2497 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (alpnErrorLog a.b) s (inst2497 u) := by
    simpa [observe,alpnErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (alpnErrorScope e)
  have target : u.rip + 2 + 12 = a.b.entry + 2511 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true :=
    (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
  rw [inst2497,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def protocolErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2499,5,[]⟩,
   ⟨b.entry+2504,2,[]⟩]

theorem protocolErrorScope (e : Loaded l a) : Scoped os.profile a.b (protocolErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2499)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem protocolError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2499) :
    ∃ t, Route engine os.profile a.b c ((protocolErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 10 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2499 := h.pc
  have r := at_inst2499 e h.frame h.live p0
  let u := inst2499 s
  have p1 : u.rip = a.b.entry + 2504 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2504 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (protocolErrorLog a.b) s (inst2504 u) := by
    simpa [observe,protocolErrorLog,p0,p1] using r.append jump
  have run := Route.block (c := c) path (protocolErrorScope e)
  have target : u.rip + 2 + 5 = a.b.entry + 2511 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2511) = true :=
    (e.executable _ (e.geometry.site (d := 2511) (by rw [size os];decide))).2
  rw [inst2504,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def missingErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2506,5,[]⟩]

theorem missingErrorScope (e : Loaded l a) : Scoped os.profile a.b (missingErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2506)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem missingError (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 2506) :
    ∃ t, Route engine os.profile a.b c ((missingErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 365 ∧ t.mem = s.mem := by
  have p0 : s.rip = a.b.entry + 2506 := h.pc
  have r := at_inst2506 e h.frame h.live p0
  let u := inst2506 s
  have p1 : u.rip = a.b.entry + 2511 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (missingErrorLog a.b) s u := by
    simpa [observe,missingErrorLog,p0] using r
  have run := Route.block (c := c) path (missingErrorScope e)
  exact ⟨_,run,⟨h.frame,h.live,p1,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

end Quic.OnClientHello.X86_64
