import Proofs.QuicDerTimeARM64Era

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

structure InMonth (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  remYr : reg s 11 = ((shiftedYear a.input n) % 400)
  offsetDays : reg s 12 = (((((value a.input n 1) + 9) % 12) * 153 + 2) / 5)
  day : reg s 22 = (value a.input n 2)
  clock : reg s 23 = clockWord a.input n

def monthOffsetLog (b : Buffers) : List Event :=
  [⟨b.entry + 408,4,[]⟩,
   ⟨b.entry + 412,4,[]⟩,
   ⟨b.entry + 416,4,[]⟩,
   ⟨b.entry + 420,4,[]⟩,
   ⟨b.entry + 424,4,[]⟩]

theorem monthOffset (e : Loaded load a) (c : InMarch a s n 408) :
    ∃ t, Runs a (monthOffsetLog a.b) s t ∧ InMonth a t n 428 := by
  have h := c.live
  have p := h.atPC
  let u103 := opd280132d s
  have r102 := site102 e p
  have p103 : At a u103 412 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u104 := op9b0d7d8c u103
  have r103 := site103 e p103
  have p104 : At a u104 416 := by
    refine ⟨?_,p103.live,p103.frame⟩
    change u103.pc + 4 = _
    rw [p103.pc,BitVec.add_assoc]
    rfl
  let u105 := op9100098c u104
  have r104 := site104 e p104
  have p105 : At a u105 420 := by
    refine ⟨?_,p104.live,p104.frame⟩
    change u104.pc + 4 = _
    rw [p104.pc,BitVec.add_assoc]
    rfl
  let u106 := opd28000ad u105
  have r105 := site105 e p105
  have p106 : At a u106 424 := by
    refine ⟨?_,p105.live,p105.frame⟩
    change u105.pc + 4 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl
  let u107 := op9acd098c u106
  have r106 := site106 e p106
  have p107 : At a u107 428 := by
    refine ⟨?_,p106.live,p106.frame⟩
    change u106.pc + 4 = _
    rw [p106.pc,BitVec.add_assoc]
    rfl
  have run := r102.append (r103.append (r104.append (r105.append (r106))))
  refine ⟨u107,run,⟨⟨p107.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.era,c.remYr,?_,c.day,c.clock⟩
  · change (reg s 12 * 153 + 2) / 5 = _
    rw [c.marchMonth]

theorem monthOffsetScope (e : Loaded load a) :
    Scoped os.profile a.b (monthOffsetLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 408) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InYear (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  era : reg s 10 = ((shiftedYear a.input n) / 400)
  remYr : reg s 11 = ((shiftedYear a.input n) % 400)
  yearDay : reg s 12 = (dayOfYear (value a.input n 1) (value a.input n 2))
  clock : reg s 23 = clockWord a.input n

def addDayLog (b : Buffers) : List Event :=
  [⟨b.entry + 428,4,[]⟩,
   ⟨b.entry + 432,4,[]⟩]

theorem addDay (e : Loaded load a) (c : InMonth a s n 428) :
    ∃ t, Runs a (addDayLog a.b) s t ∧ InYear a t n 436 := by
  have h := c.live
  have p := h.atPC
  let u108 := op8b16018c s
  have r107 := site107 e p
  have p108 : At a u108 432 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u109 := opd100058c u108
  have r108 := site108 e p108
  have p109 : At a u109 436 := by
    refine ⟨?_,p108.live,p108.frame⟩
    change u108.pc + 4 = _
    rw [p108.pc,BitVec.add_assoc]
    rfl
  have run := r107.append (r108)
  refine ⟨u109,run,⟨⟨p109.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.era,c.remYr,?_,c.clock⟩
  · change reg s 12 + reg s 22 - 1 = _
    rw [c.offsetDays,c.day];rfl

theorem addDayScope (e : Loaded load a) :
    Scoped os.profile a.b (addDayLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 428) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 432) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
