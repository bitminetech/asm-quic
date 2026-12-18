import Proofs.QuicDerTimeARM64YearDay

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

theorem widenShift (x : Address) :
    BitVec.setWidth 64 (BitVec.setWidth 65 x >>> 2) = x >>> 2 := by
  apply BitVec.eq_of_toNat_eq
  have h := x.isLt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

structure WithPartial (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  remYr : reg s 11 = ((shiftedYear a.input n) % 400)
  yearDay : reg s 12 = (dayOfYear (value a.input n 1) (value a.input n 2))
  clock : reg s 23 = clockWord a.input n
  partialDays : reg s 14 = (((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2))

def partialCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 436,4,[]⟩,
   ⟨b.entry + 440,4,[]⟩,
   ⟨b.entry + 444,4,[]⟩]

theorem partialCount (e : Loaded load a) (c : InYear a s n 436) :
    ∃ t, Runs a (partialCountLog a.b) s t ∧ WithPartial a t n 448 := by
  have h := c.live
  have p := h.atPC
  let u110 := opd2802dad s
  have r109 := site109 e p
  have p110 : At a u110 440 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u111 := op9b0d7d6e u110
  have r110 := site110 e p110
  have p111 : At a u111 444 := by
    refine ⟨?_,p110.live,p110.frame⟩
    change u110.pc + 4 = _
    rw [p110.pc,BitVec.add_assoc]
    rfl
  let u112 := op8b4b09ce u111
  have r111 := site111 e p111
  have p112 : At a u112 448 := by
    refine ⟨?_,p111.live,p111.frame⟩
    change u111.pc + 4 = _
    rw [p111.pc,BitVec.add_assoc]
    rfl
  have run := r109.append (r110.append (r111))
  refine ⟨u112,run,⟨⟨p112.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.era,c.remYr,c.yearDay,c.clock,?_⟩
  · change reg s 11 * 365 + BitVec.setWidth 64 (BitVec.setWidth 65 (reg s 11) >>> 2) = _
    rw [c.remYr,widenShift];rfl

theorem partialCountScope (e : Loaded load a) :
    Scoped os.profile a.b (partialCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 436) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure WithCenturies (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  yearDay : reg s 12 = (dayOfYear (value a.input n 1) (value a.input n 2))
  clock : reg s 23 = clockWord a.input n
  partialDays : reg s 14 = (((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2))
  centuries : reg s 15 = (((shiftedYear a.input n) % 400) / 100)

def centuryCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 448,4,[]⟩,
   ⟨b.entry + 452,4,[]⟩]

theorem centuryCount (e : Loaded load a) (c : WithPartial a s n 448) :
    ∃ t, Runs a (centuryCountLog a.b) s t ∧ WithCenturies a t n 456 := by
  have h := c.live
  have p := h.atPC
  let u113 := opd2800c8d s
  have r112 := site112 e p
  have p113 : At a u113 452 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u114 := op9acd096f u113
  have r113 := site113 e p113
  have p114 : At a u114 456 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change u113.pc + 4 = _
    rw [p113.pc,BitVec.add_assoc]
    rfl
  have run := r112.append (r113)
  refine ⟨u114,run,⟨⟨p114.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.era,c.yearDay,c.clock,c.partialDays,?_⟩
  · change reg s 11 / 100 = _
    rw [c.remYr]

theorem centuryCountScope (e : Loaded load a) :
    Scoped os.profile a.b (centuryCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure WithElapsed (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  elapsed : reg s 14 = (yearDays ((shiftedYear a.input n) % 400) + (dayOfYear (value a.input n 1) (value a.input n 2)))
  clock : reg s 23 = clockWord a.input n

def elapsedDaysLog (b : Buffers) : List Event :=
  [⟨b.entry + 456,4,[]⟩,
   ⟨b.entry + 460,4,[]⟩]

theorem elapsedDays (e : Loaded load a) (c : WithCenturies a s n 456) :
    ∃ t, Runs a (elapsedDaysLog a.b) s t ∧ WithElapsed a t n 464 := by
  have h := c.live
  have p := h.atPC
  let u115 := opcb0f01ce s
  have r114 := site114 e p
  have p115 : At a u115 460 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u116 := op8b0c01ce u115
  have r115 := site115 e p115
  have p116 : At a u116 464 := by
    refine ⟨?_,p115.live,p115.frame⟩
    change u115.pc + 4 = _
    rw [p115.pc,BitVec.add_assoc]
    rfl
  have run := r114.append (r115)
  refine ⟨u116,run,⟨⟨p116.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.era,?_,c.clock⟩
  · change reg s 14 - reg s 15 + reg s 12 = _
    rw [c.partialDays,c.centuries,c.yearDay];rfl

theorem elapsedDaysScope (e : Loaded load a) :
    Scoped os.profile a.b (elapsedDaysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
