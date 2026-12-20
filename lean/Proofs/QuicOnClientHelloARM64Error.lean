import Proofs.QuicOnClientHelloARM64GuardSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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
  [⟨b.entry+1972,4,[]⟩,
   ⟨b.entry+1976,4,[]⟩]

theorem decodeErrorScope (e : Loaded l a) : Scoped os.profile a.b (decodeErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1972)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1976)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem decodeError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 1972) :
    ∃ t, Route engine os.profile a.b c ((decodeErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 306 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 1972 := h.pc
  have r := at_inst1972 e h.frame h.live p0
  let u := inst1972 s
  have p1 : u.pc = a.b.entry + 1976 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst1976 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (decodeErrorLog a.b) s (inst1976 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (decodeErrorScope e)
  have target : u.pc + 48 = a.b.entry + 2024 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst1976,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def illegalErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+1980,4,[]⟩,
   ⟨b.entry+1984,4,[]⟩]

theorem illegalErrorScope (e : Loaded l a) : Scoped os.profile a.b (illegalErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1980)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1984)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem illegalError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 1980) :
    ∃ t, Route engine os.profile a.b c ((illegalErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 303 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 1980 := h.pc
  have r := at_inst1980 e h.frame h.live p0
  let u := inst1980 s
  have p1 : u.pc = a.b.entry + 1984 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst1984 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (illegalErrorLog a.b) s (inst1984 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (illegalErrorScope e)
  have target : u.pc + 40 = a.b.entry + 2024 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst1984,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def versionErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+1988,4,[]⟩,
   ⟨b.entry+1992,4,[]⟩]

theorem versionErrorScope (e : Loaded l a) : Scoped os.profile a.b (versionErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1988)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1992)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 1988) :
    ∃ t, Route engine os.profile a.b c ((versionErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 326 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 1988 := h.pc
  have r := at_inst1988 e h.frame h.live p0
  let u := inst1988 s
  have p1 : u.pc = a.b.entry + 1992 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst1992 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (versionErrorLog a.b) s (inst1992 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (versionErrorScope e)
  have target : u.pc + 32 = a.b.entry + 2024 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst1992,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def handshakeErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+1996,4,[]⟩,
   ⟨b.entry+2000,4,[]⟩]

theorem handshakeErrorScope (e : Loaded l a) : Scoped os.profile a.b (handshakeErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1996)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2000)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem handshakeError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 1996) :
    ∃ t, Route engine os.profile a.b c ((handshakeErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 296 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 1996 := h.pc
  have r := at_inst1996 e h.frame h.live p0
  let u := inst1996 s
  have p1 : u.pc = a.b.entry + 2000 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2000 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (handshakeErrorLog a.b) s (inst2000 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (handshakeErrorScope e)
  have target : u.pc + 24 = a.b.entry + 2024 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst2000,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def alpnErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2004,4,[]⟩,
   ⟨b.entry+2008,4,[]⟩]

theorem alpnErrorScope (e : Loaded l a) : Scoped os.profile a.b (alpnErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2004)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2008)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 2004) :
    ∃ t, Route engine os.profile a.b c ((alpnErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 376 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 2004 := h.pc
  have r := at_inst2004 e h.frame h.live p0
  let u := inst2004 s
  have p1 : u.pc = a.b.entry + 2008 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2008 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (alpnErrorLog a.b) s (inst2008 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (alpnErrorScope e)
  have target : u.pc + 16 = a.b.entry + 2024 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst2008,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def protocolErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2012,4,[]⟩,
   ⟨b.entry+2016,4,[]⟩]

theorem protocolErrorScope (e : Loaded l a) : Scoped os.profile a.b (protocolErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2012)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2016)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem protocolError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 2012) :
    ∃ t, Route engine os.profile a.b c ((protocolErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 10 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 2012 := h.pc
  have r := at_inst2012 e h.frame h.live p0
  let u := inst2012 s
  have p1 : u.pc = a.b.entry + 2016 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst2016 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (protocolErrorLog a.b) s (inst2016 u) := by
    exact r.append jump
  have run := Route.block (c := c) path (protocolErrorScope e)
  have target : u.pc + 8 = a.b.entry + 2024 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst2016,target] at run
  exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

def missingErrorLog (b : Buffers) : List Event :=
  [⟨b.entry+2020,4,[]⟩]

theorem missingErrorScope (e : Loaded l a) : Scoped os.profile a.b (missingErrorLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2020)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem missingError (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 2020) :
    ∃ t, Route engine os.profile a.b c ((missingErrorLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 365 ∧ t.mem = s.mem := by
  have p0 : s.pc = a.b.entry + 2020 := h.pc
  have r := at_inst2020 e h.frame h.live p0
  let u := inst2020 s
  have p1 : u.pc = a.b.entry + 2024 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (missingErrorLog a.b) s u := by
    exact r
  have run := Route.block (c := c) path (missingErrorScope e)
  exact ⟨_,run,⟨h.frame,h.live,p1,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

end Quic.OnClientHello.ARM64
