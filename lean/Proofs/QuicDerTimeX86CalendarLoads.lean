import Proofs.QuicDerTimeX86CalendarYear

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

structure DateReg (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)

def dateReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 213,5,[(.read,frameBase b+24,8)]⟩,
   ⟨b.entry + 218,5,[(.read,frameBase b+32,8)]⟩]

theorem dateRead (e : Loaded load a) (c : YearReg a s n (yearWord a.input n) 213) :
    ∃ t, Runs a (dateReadLog a.b) s t ∧ DateReg a t n 223 := by
  have h := c.fields.live
  have a0 : frameBase a.b + 24 = a.b.field os.profile 1 := (fieldPlace a 1).symm
  have a1 : frameBase a.b + 32 = a.b.field os.profile 2 := (fieldPlace a 2).symm
  have p := h.atPC
  let u56 := op4c8b642418 s
  have r55 := site55 e p
  have p56 : At a u56 218 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u57 := op4c8b6c2420 u56
  have r56 := site56 e p56
  have p57 : At a u57 223 := by
    refine ⟨?_,p56.live,p56.frame⟩
    change u56.rip + 5 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have run := r55.append (r56)
  have sp56 : u56.regs.rsp = frameBase a.b := h.stack
  simp only [observe,p.pc,h.stack,p56.pc,sp56,
    Ea.addr,Ea.offset,Regs.get,Size.bytes,List.cons_append,List.nil_append,
    show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  refine ⟨u57,run,⟨⟨⟨p57.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,?_,?_⟩
  · change s.mem.readSize .q (s.regs.rsp+24) = _
    rw [h.stack]
    exact (congrArg (s.mem.readSize .q) a0).trans (c.fields.read e 1 (by decide))
  · change s.mem.readSize .q (s.regs.rsp+32) = _
    rw [h.stack]
    exact (congrArg (s.mem.readSize .q) a1).trans (c.fields.read e 2 (by decide))

theorem dateReadScope (e : Loaded load a) :
    Scoped os.profile a.b (dateReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 213) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+24,8) from .inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 218) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+32,8) from .inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide))))))) ?_
  exact Scoped.empty

structure ClockRegs (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  hour : s.regs.rax = (value a.input n 3)
  minute : s.regs.rdx = (value a.input n 4)
  second : s.regs.rcx = (value a.input n 5)

def clockReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 314,5,[(.read,frameBase b+40,8)]⟩,
   ⟨b.entry + 319,5,[(.read,frameBase b+48,8)]⟩,
   ⟨b.entry + 324,5,[(.read,frameBase b+56,8)]⟩]

theorem clockRead (e : Loaded load a) (c : DateReg a s n 314) :
    ∃ t, Runs a (clockReadLog a.b) s t ∧ ClockRegs a t n 329 := by
  have h := c.fields.live
  have a0 : frameBase a.b + 40 = a.b.field os.profile 3 := (fieldPlace a 3).symm
  have a1 : frameBase a.b + 48 = a.b.field os.profile 4 := (fieldPlace a 4).symm
  have a2 : frameBase a.b + 56 = a.b.field os.profile 5 := (fieldPlace a 5).symm
  have p := h.atPC
  let u83 := op488b442428 s
  have r82 := site82 e p
  have p83 : At a u83 319 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u84 := op488b542430 u83
  have r83 := site83 e p83
  have p84 : At a u84 324 := by
    refine ⟨?_,p83.live,p83.frame⟩
    change u83.rip + 5 = _
    rw [p83.pc,BitVec.add_assoc]
    rfl
  let u85 := op488b4c2438 u84
  have r84 := site84 e p84
  have p85 : At a u85 329 := by
    refine ⟨?_,p84.live,p84.frame⟩
    change u84.rip + 5 = _
    rw [p84.pc,BitVec.add_assoc]
    rfl
  have run := r82.append (r83.append (r84))
  have sp83 : u83.regs.rsp = frameBase a.b := h.stack
  have sp84 : u84.regs.rsp = frameBase a.b := h.stack
  simp only [observe,p.pc,h.stack,p83.pc,sp83,p84.pc,sp84,
    Ea.addr,Ea.offset,Regs.get,Size.bytes,List.cons_append,List.nil_append,
    show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  refine ⟨u85,run,⟨⟨⟨p85.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,?_,?_,?_⟩
  · change s.mem.readSize .q (s.regs.rsp+40) = _
    rw [h.stack]
    exact (congrArg (s.mem.readSize .q) a0).trans (c.fields.read e 3 (by decide))
  · change s.mem.readSize .q (s.regs.rsp+48) = _
    rw [h.stack]
    exact (congrArg (s.mem.readSize .q) a1).trans (c.fields.read e 4 (by decide))
  · change s.mem.readSize .q (s.regs.rsp+56) = _
    rw [h.stack]
    exact (congrArg (s.mem.readSize .q) a2).trans (c.fields.read e 5 (by decide))

theorem clockReadScope (e : Loaded load a) :
    Scoped os.profile a.b (clockReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 314) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+40,8) from .inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 319) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+48,8) from .inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 324) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
