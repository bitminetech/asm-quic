import Proofs.QuicDerTimeARM64Shift

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

structure InEra (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  remYr : reg s 11 = ((shiftedYear a.input n) % 400)
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  clock : reg s 23 = clockWord a.input n

def toEraLog (b : Buffers) : List Event :=
  [⟨b.entry + 380,4,[]⟩,
   ⟨b.entry + 384,4,[]⟩,
   ⟨b.entry + 388,4,[]⟩]

theorem toEra (e : Loaded load a) (c : Shifted a s n 380) :
    ∃ t, Runs a (toEraLog a.b) s t ∧ InEra a t n 392 := by
  have h := c.live
  have p := h.atPC
  let u96 := opd2803209 s
  have r95 := site95 e p
  have p96 : At a u96 384 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u97 := op9ac90a8a u96
  have r96 := site96 e p96
  have p97 : At a u97 388 := by
    refine ⟨?_,p96.live,p96.frame⟩
    change u96.pc + 4 = _
    rw [p96.pc,BitVec.add_assoc]
    rfl
  let u98 := op9b09d14b u97
  have r97 := site97 e p97
  have p98 : At a u98 392 := by
    refine ⟨?_,p97.live,p97.frame⟩
    change u97.pc + 4 = _
    rw [p97.pc,BitVec.add_assoc]
    rfl
  have run := r95.append (r96.append (r97))
  refine ⟨u98,run,⟨⟨p98.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,?_,?_,c.month,c.day,c.clock⟩
  · change reg s 20 / 400#64 = _
    rw [c.shifted];rfl
  · change reg s 20 - reg s 20 / 400#64 * 400#64 = _
    rw [c.shifted,remainder];rfl

theorem toEraScope (e : Loaded load a) :
    Scoped os.profile a.b (toEraLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InMarch (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  remYr : reg s 11 = ((shiftedYear a.input n) % 400)
  marchMonth : reg s 12 = (((value a.input n 1) + 9) % 12)
  day : reg s 22 = (value a.input n 2)
  clock : reg s 23 = clockWord a.input n

def moveMonthLog (b : Buffers) : List Event :=
  [⟨b.entry + 392,4,[]⟩,
   ⟨b.entry + 396,4,[]⟩,
   ⟨b.entry + 400,4,[]⟩,
   ⟨b.entry + 404,4,[]⟩]

theorem moveMonth (e : Loaded load a) (c : InEra a s n 392) :
    ∃ t, Runs a (moveMonthLog a.b) s t ∧ InMarch a t n 408 := by
  have h := c.live
  have p := h.atPC
  let u99 := op910026ac s
  have r98 := site98 e p
  have p99 : At a u99 396 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u100 := opd280018d u99
  have r99 := site99 e p99
  have p100 : At a u100 400 := by
    refine ⟨?_,p99.live,p99.frame⟩
    change u99.pc + 4 = _
    rw [p99.pc,BitVec.add_assoc]
    rfl
  let u101 := op9acd098e u100
  have r100 := site100 e p100
  have p101 : At a u101 404 := by
    refine ⟨?_,p100.live,p100.frame⟩
    change u100.pc + 4 = _
    rw [p100.pc,BitVec.add_assoc]
    rfl
  let u102 := op9b0db1cc u101
  have r101 := site101 e p101
  have p102 : At a u102 408 := by
    refine ⟨?_,p101.live,p101.frame⟩
    change u101.pc + 4 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  have run := r98.append (r99.append (r100.append (r101)))
  refine ⟨u102,run,⟨⟨p102.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.era,c.remYr,?_,c.day,c.clock⟩
  · change (reg s 21 + 9) - (reg s 21 + 9) / 12 * 12 = _
    rw [c.month,remainder]

theorem moveMonthScope (e : Loaded load a) :
    Scoped os.profile a.b (moveMonthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 392) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 404) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
