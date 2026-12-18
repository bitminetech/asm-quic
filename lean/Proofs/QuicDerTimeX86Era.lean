import Proofs.QuicDerTimeX86Shift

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

structure EraPair (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  eraTmp : s.regs.rax = ((shiftedYear a.input n) / 400)
  remTmp : s.regs.rdx = ((shiftedYear a.input n) % 400)
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def divideEraLog (b : Buffers) : List Event :=
  [⟨b.entry + 389,3,[]⟩,
   ⟨b.entry + 392,2,[]⟩,
   ⟨b.entry + 394,5,[]⟩,
   ⟨b.entry + 399,3,[]⟩]

theorem divideEra (e : Loaded load a) (c : Shifted a s n 389) :
    ∃ t, Runs a (divideEraLog a.b) s t ∧ EraPair a t n 402 := by
  have div := divideLow s.regs.rbp 400#64 (by decide)
  have h := c.live
  have p := h.atPC
  let u100 := op4889e8 s
  have r99 := site99 e p
  have p100 : At a u100 392 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u101 := op31d2 u100
  have r100 := site100 e p100
  have p101 : At a u101 394 := by
    refine ⟨?_,p100.live,p100.frame⟩
    change u100.rip + 2 = _
    rw [p100.pc,BitVec.add_assoc]
    rfl
  let u102 := opb990010000 u101
  have r101 := site101 e p101
  have p102 : At a u102 399 := by
    refine ⟨?_,p101.live,p101.frame⟩
    change u101.rip + 5 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  let u103 := op48f7f1 u102
  have r102 := site102 e p102 ⟨_,div⟩
  have p103 : At a u103 402 := by
    refine ⟨?_,p102.live,p102.frame⟩
    change u102.rip + 3 = _
    rw [p102.pc,BitVec.add_assoc]
    rfl
  have run := r99.append (r100.append (r101.append (r102)))
  simp only [observe,p.pc,p100.pc,p101.pc,p102.pc,List.cons_append,List.nil_append] at run
  refine ⟨u103,run,⟨⟨p103.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,?_,?_,c.month,c.day,c.clock⟩
  · change ((Value.divPairU .q 0 s.regs.rbp 400#64).getD (0,0)).1 = _
    rw [div,c.shifted];rfl
  · change ((Value.divPairU .q 0 s.regs.rbp 400#64).getD (0,0)).2 = _
    rw [div,c.shifted];rfl

theorem divideEraScope (e : Loaded load a) :
    Scoped os.profile a.b (divideEraLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 389) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 392) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 394) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 399) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InEra (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  remYr : s.regs.r9 = ((shiftedYear a.input n) % 400)
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def toEraLog (b : Buffers) : List Event :=
  [⟨b.entry + 402,3,[]⟩,
   ⟨b.entry + 405,3,[]⟩]

theorem toEra (e : Loaded load a) (c : EraPair a s n 402) :
    ∃ t, Runs a (toEraLog a.b) s t ∧ InEra a t n 408 := by
  have h := c.live
  have p := h.atPC
  let u104 := op4989c0 s
  have r103 := site103 e p
  have p104 : At a u104 405 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u105 := op4989d1 u104
  have r104 := site104 e p104
  have p105 : At a u105 408 := by
    refine ⟨?_,p104.live,p104.frame⟩
    change u104.rip + 3 = _
    rw [p104.pc,BitVec.add_assoc]
    rfl
  have run := r103.append (r104)
  simp only [observe,p.pc,p104.pc,List.cons_append,List.nil_append] at run
  refine ⟨u105,run,⟨⟨p105.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,?_,?_,c.month,c.day,c.clock⟩
  · exact c.eraTmp
  · exact c.remTmp

theorem toEraScope (e : Loaded load a) :
    Scoped os.profile a.b (toEraLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 402) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 405) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InMarch (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  era : s.regs.r8 = ((shiftedYear a.input n) / 400)
  remYr : s.regs.r9 = ((shiftedYear a.input n) % 400)
  marchMonth : s.regs.rdx = (((value a.input n 1) + 9) % 12)
  day : s.regs.r13 = (value a.input n 2)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def moveMonthLog (b : Buffers) : List Event :=
  [⟨b.entry + 408,5,[]⟩,
   ⟨b.entry + 413,2,[]⟩,
   ⟨b.entry + 415,5,[]⟩,
   ⟨b.entry + 420,3,[]⟩]

theorem moveMonth (e : Loaded load a) (c : InEra a s n 408) :
    ∃ t, Runs a (moveMonthLog a.b) s t ∧ InMarch a t n 423 := by
  have div := divideLow (s.regs.r12+9) 12#64 (by decide)
  have h := c.live
  have p := h.atPC
  let u106 := op498d442409 s
  have r105 := site105 e p
  have p106 : At a u106 413 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u107 := op31d2 u106
  have r106 := site106 e p106
  have p107 : At a u107 415 := by
    refine ⟨?_,p106.live,p106.frame⟩
    change u106.rip + 2 = _
    rw [p106.pc,BitVec.add_assoc]
    rfl
  let u108 := opb90c000000 u107
  have r107 := site107 e p107
  have p108 : At a u108 420 := by
    refine ⟨?_,p107.live,p107.frame⟩
    change u107.rip + 5 = _
    rw [p107.pc,BitVec.add_assoc]
    rfl
  let u109 := op48f7f1 u108
  have r108 := site108 e p108 ⟨_,div⟩
  have p109 : At a u109 423 := by
    refine ⟨?_,p108.live,p108.frame⟩
    change u108.rip + 3 = _
    rw [p108.pc,BitVec.add_assoc]
    rfl
  have run := r105.append (r106.append (r107.append (r108)))
  simp only [observe,p.pc,p106.pc,p107.pc,p108.pc,List.cons_append,List.nil_append] at run
  refine ⟨u109,run,⟨⟨p109.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.era,c.remYr,?_,c.day,c.clock⟩
  · change ((Value.divPairU .q 0 (s.regs.r12+9) 12#64).getD (0,0)).2 = _
    rw [div,c.month];rfl

theorem moveMonthScope (e : Loaded load a) :
    Scoped os.profile a.b (moveMonthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 408) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 413) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 415) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
