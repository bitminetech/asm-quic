import Proofs.QuicDerTimeX86Era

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

structure InMonth (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  remYr : s.regs.r9 = ((shiftedYear a.input n) % 400)
  offsetDays : s.regs.rax = (((((value a.input n 1) + 9) % 12) * 153 + 2) / 5)
  day : s.regs.r13 = (value a.input n 2)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def monthOffsetLog (b : Buffers) : List Event :=
  [⟨b.entry + 423,7,[]⟩,
   ⟨b.entry + 430,4,[]⟩,
   ⟨b.entry + 434,2,[]⟩,
   ⟨b.entry + 436,5,[]⟩,
   ⟨b.entry + 441,3,[]⟩]

theorem monthOffset (e : Loaded load a) (c : InMarch a s n 423) :
    ∃ t, Runs a (monthOffsetLog a.b) s t ∧ InMonth a t n 444 := by
  have div := divideLow ((Value.imulPair .q s.regs.rdx 153).1+2) 5#64 (by decide)
  have h := c.live
  have p := h.atPC
  let u110 := op4869c299000000 s
  have r109 := site109 e p
  have p110 : At a u110 430 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u111 := op4883c002 u110
  have r110 := site110 e p110
  have p111 : At a u111 434 := by
    refine ⟨?_,p110.live,p110.frame⟩
    change u110.rip + 4 = _
    rw [p110.pc,BitVec.add_assoc]
    rfl
  let u112 := op31d2 u111
  have r111 := site111 e p111
  have p112 : At a u112 436 := by
    refine ⟨?_,p111.live,p111.frame⟩
    change u111.rip + 2 = _
    rw [p111.pc,BitVec.add_assoc]
    rfl
  let u113 := opb905000000 u112
  have r112 := site112 e p112
  have p113 : At a u113 441 := by
    refine ⟨?_,p112.live,p112.frame⟩
    change u112.rip + 5 = _
    rw [p112.pc,BitVec.add_assoc]
    rfl
  let u114 := op48f7f1 u113
  have r113 := site113 e p113 ⟨_,div⟩
  have p114 : At a u114 444 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change u113.rip + 3 = _
    rw [p113.pc,BitVec.add_assoc]
    rfl
  have run := r109.append (r110.append (r111.append (r112.append (r113))))
  simp only [observe,p.pc,p110.pc,p111.pc,p112.pc,p113.pc,List.cons_append,List.nil_append] at run
  refine ⟨u114,run,⟨⟨p114.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.era,c.remYr,?_,c.day,c.clock⟩
  · change ((Value.divPairU .q 0 ((Value.imulPair .q s.regs.rdx 153).1+2) 5#64).getD (0,0)).1 = _
    rw [div,scaled,c.marchMonth];rfl

theorem monthOffsetScope (e : Loaded load a) :
    Scoped os.profile a.b (monthOffsetLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 423) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 430) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 434) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 441) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InYear (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  remYr : s.regs.r9 = ((shiftedYear a.input n) % 400)
  yearDay : s.regs.r10 = (dayOfYear (value a.input n 1) (value a.input n 2))
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def addDayLog (b : Buffers) : List Event :=
  [⟨b.entry + 444,3,[]⟩,
   ⟨b.entry + 447,3,[]⟩,
   ⟨b.entry + 450,3,[]⟩]

theorem addDay (e : Loaded load a) (c : InMonth a s n 444) :
    ∃ t, Runs a (addDayLog a.b) s t ∧ InYear a t n 453 := by
  have h := c.live
  have p := h.atPC
  let u115 := op4c01e8 s
  have r114 := site114 e p
  have p115 : At a u115 447 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u116 := op48ffc8 u115
  have r115 := site115 e p115
  have p116 : At a u116 450 := by
    refine ⟨?_,p115.live,p115.frame⟩
    change u115.rip + 3 = _
    rw [p115.pc,BitVec.add_assoc]
    rfl
  let u117 := op4989c2 u116
  have r116 := site116 e p116
  have p117 : At a u117 453 := by
    refine ⟨?_,p116.live,p116.frame⟩
    change u116.rip + 3 = _
    rw [p116.pc,BitVec.add_assoc]
    rfl
  have run := r114.append (r115.append (r116))
  simp only [observe,p.pc,p115.pc,p116.pc,List.cons_append,List.nil_append] at run
  refine ⟨u117,run,⟨⟨p117.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.era,c.remYr,?_,c.clock⟩
  · change s.regs.rax + s.regs.r13 - 1 = _
    rw [c.offsetDays,c.day];rfl

theorem addDayScope (e : Loaded load a) :
    Scoped os.profile a.b (addDayLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 444) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 447) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 450) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
