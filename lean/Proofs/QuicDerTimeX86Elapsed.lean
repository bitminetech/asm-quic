import Proofs.QuicDerTimeX86YearDay

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n : Nat}

structure WithPartial (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  remYr : s.regs.r9 = ((shiftedYear a.input n) % 400)
  yearDay : s.regs.r10 = (dayOfYear (value a.input n 1) (value a.input n 2))
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n
  partialDays : s.regs.r11 = (((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2))

def partialCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 453,7,[]⟩,
   ⟨b.entry + 460,3,[]⟩,
   ⟨b.entry + 463,4,[]⟩,
   ⟨b.entry + 467,3,[]⟩]

theorem partialCount (e : Loaded load a) (c : InYear a s n 453) :
    ∃ t, Runs a (partialCountLog a.b) s t ∧ WithPartial a t n 470 := by
  have h := c.live
  have p := h.atPC
  let u118 := op4d69d96d010000 s
  have r117 := site117 e p
  have p118 : At a u118 460 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u119 := op4c89c8 u118
  have r118 := site118 e p118
  have p119 : At a u119 463 := by
    refine ⟨?_,p118.live,p118.frame⟩
    change u118.rip + 3 = _
    rw [p118.pc,BitVec.add_assoc]
    rfl
  let u120 := op48c1e802 u119
  have r119 := site119 e p119
  have p120 : At a u120 467 := by
    refine ⟨?_,p119.live,p119.frame⟩
    change u119.rip + 4 = _
    rw [p119.pc,BitVec.add_assoc]
    rfl
  let u121 := op4901c3 u120
  have r120 := site120 e p120
  have p121 : At a u121 470 := by
    refine ⟨?_,p120.live,p120.frame⟩
    change u120.rip + 3 = _
    rw [p120.pc,BitVec.add_assoc]
    rfl
  have run := r117.append (r118.append (r119.append (r120)))
  simp only [observe,p.pc,p118.pc,p119.pc,p120.pc,List.cons_append,List.nil_append] at run
  refine ⟨u121,run,⟨⟨p121.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.era,c.remYr,c.yearDay,c.clock,?_⟩
  · change (Value.imulPair .q s.regs.r9 365).1 + (s.regs.r9 >>> 2) = _
    rw [scaled,c.remYr];rfl

theorem partialCountScope (e : Loaded load a) :
    Scoped os.profile a.b (partialCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 453) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 463) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 467) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure WithCenturies (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  yearDay : s.regs.r10 = (dayOfYear (value a.input n 1) (value a.input n 2))
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n
  partialDays : s.regs.r11 = (((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2))
  centuries : s.regs.rax = (((shiftedYear a.input n) % 400) / 100)

def centuryCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 470,3,[]⟩,
   ⟨b.entry + 473,2,[]⟩,
   ⟨b.entry + 475,5,[]⟩,
   ⟨b.entry + 480,3,[]⟩]

theorem centuryCount (e : Loaded load a) (c : WithPartial a s n 470) :
    ∃ t, Runs a (centuryCountLog a.b) s t ∧ WithCenturies a t n 483 := by
  have div := divideLow s.regs.r9 100#64 (by decide)
  have h := c.live
  have p := h.atPC
  let u122 := op4c89c8 s
  have r121 := site121 e p
  have p122 : At a u122 473 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u123 := op31d2 u122
  have r122 := site122 e p122
  have p123 : At a u123 475 := by
    refine ⟨?_,p122.live,p122.frame⟩
    change u122.rip + 2 = _
    rw [p122.pc,BitVec.add_assoc]
    rfl
  let u124 := opb964000000 u123
  have r123 := site123 e p123
  have p124 : At a u124 480 := by
    refine ⟨?_,p123.live,p123.frame⟩
    change u123.rip + 5 = _
    rw [p123.pc,BitVec.add_assoc]
    rfl
  let u125 := op48f7f1 u124
  have r124 := site124 e p124 ⟨_,div⟩
  have p125 : At a u125 483 := by
    refine ⟨?_,p124.live,p124.frame⟩
    change u124.rip + 3 = _
    rw [p124.pc,BitVec.add_assoc]
    rfl
  have run := r121.append (r122.append (r123.append (r124)))
  simp only [observe,p.pc,p122.pc,p123.pc,p124.pc,List.cons_append,List.nil_append] at run
  refine ⟨u125,run,⟨⟨p125.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.era,c.yearDay,c.clock,c.partialDays,?_⟩
  · change ((Value.divPairU .q 0 s.regs.r9 100#64).getD (0,0)).1 = _
    rw [div,c.remYr];rfl

theorem centuryCountScope (e : Loaded load a) :
    Scoped os.profile a.b (centuryCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 470) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 473) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 475) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 480) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure WithElapsed (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  elapsed : s.regs.r11 = (yearDays ((shiftedYear a.input n) % 400) + (dayOfYear (value a.input n 1) (value a.input n 2)))
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def elapsedDaysLog (b : Buffers) : List Event :=
  [⟨b.entry + 483,3,[]⟩,
   ⟨b.entry + 486,3,[]⟩]

theorem elapsedDays (e : Loaded load a) (c : WithCenturies a s n 483) :
    ∃ t, Runs a (elapsedDaysLog a.b) s t ∧ WithElapsed a t n 489 := by
  have h := c.live
  have p := h.atPC
  let u126 := op4929c3 s
  have r125 := site125 e p
  have p126 : At a u126 486 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u127 := op4d01d3 u126
  have r126 := site126 e p126
  have p127 : At a u127 489 := by
    refine ⟨?_,p126.live,p126.frame⟩
    change u126.rip + 3 = _
    rw [p126.pc,BitVec.add_assoc]
    rfl
  have run := r125.append (r126)
  simp only [observe,p.pc,p126.pc,List.cons_append,List.nil_append] at run
  refine ⟨u127,run,⟨⟨p127.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.era,?_,c.clock⟩
  · change s.regs.r11 - s.regs.rax + s.regs.r10 = _
    rw [c.partialDays,c.centuries,c.yearDay];rfl

theorem elapsedDaysScope (e : Loaded load a) :
    Scoped os.profile a.b (elapsedDaysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 483) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 486) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
