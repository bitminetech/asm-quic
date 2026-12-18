import Proofs.QuicDerTimeX86Elapsed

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

structure FullCount (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  cycle : s.regs.rax = (fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2))
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def fullCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 489,7,[]⟩,
   ⟨b.entry + 496,3,[]⟩]

theorem fullCount (e : Loaded load a) (c : WithElapsed a s n 489) :
    ∃ t, Runs a (fullCountLog a.b) s t ∧ FullCount a t n 499 := by
  have h := c.live
  have p := h.atPC
  let u128 := op4969c0b13a0200 s
  have r127 := site127 e p
  have p128 : At a u128 496 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u129 := op4c01d8 u128
  have r128 := site128 e p128
  have p129 : At a u129 499 := by
    refine ⟨?_,p128.live,p128.frame⟩
    change u128.rip + 3 = _
    rw [p128.pc,BitVec.add_assoc]
    rfl
  have run := r127.append (r128)
  simp only [observe,p.pc,p128.pc,List.cons_append,List.nil_append] at run
  refine ⟨u129,run,⟨⟨p129.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,?_,c.clock⟩
  · change (Value.imulPair .q s.regs.r8 146097).1 + s.regs.r11 = _
    rw [scaled,c.era,c.elapsed];rfl

theorem fullCountScope (e : Loaded load a) :
    Scoped os.profile a.b (fullCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 489) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure SinceEpoch (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  diff : s.regs.rax = ((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def offsetEpochLog (b : Buffers) : List Event :=
  [⟨b.entry + 499,6,[]⟩]

theorem offsetEpoch (e : Loaded load a) (c : FullCount a s n 499) :
    ∃ t, Runs a (offsetEpochLog a.b) s t ∧ SinceEpoch a t n 505 := by
  have h := c.live
  have p := h.atPC
  let u130 := op482d6cfa0a00 s
  have r129 := site129 e p
  have p130 : At a u130 505 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r129
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  refine ⟨u130,run,⟨⟨p130.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,?_,c.clock⟩
  · change s.regs.rax - 719468 = _
    rw [c.cycle]

theorem offsetEpochScope (e : Loaded load a) :
    Scoped os.profile a.b (offsetEpochLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 499) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Stamped (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  result : s.regs.rax = (unixWord a.input n)

def addTimeLog (b : Buffers) : List Event :=
  [⟨b.entry + 505,7,[]⟩,
   ⟨b.entry + 512,4,[(.read,frameBase b,8)]⟩]

theorem addTime (e : Loaded load a) (c : SinceEpoch a s n 505) :
    ∃ t, Runs a (addTimeLog a.b) s t ∧ Stamped a t n 516 := by
  have fit : (frameBase a.b).toNat+8 ≤ 2^64 := by
    have cell := e.geometry.countCell
    rw [stageBase] at cell
    exact cell.fit
  have h := c.live
  have p := h.atPC
  let u131 := op4869c080510100 s
  have r130 := site130 e p
  have p131 : At a u131 512 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u132 := op48030424 u131
  have r131 := site131 e p131
  have p132 : At a u132 516 := by
    refine ⟨?_,p131.live,p131.frame⟩
    change u131.rip + 4 = _
    rw [p131.pc,BitVec.add_assoc]
    rfl
  have run := r130.append (r131)
  simp only [observe,p.pc,p131.pc,List.cons_append,List.nil_append] at run
  have sp : u131.regs.rsp = frameBase a.b := h.stack
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,sp] at run
  refine ⟨u132,run,⟨⟨p132.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,?_⟩
  · change (Value.imulPair .q s.regs.rax 86400).1 + s.mem.readSize .q s.regs.rsp = _
    rw [scaled,c.diff,h.stack,read_word _ _ fit,c.clock];rfl

theorem addTimeScope (e : Loaded load a) :
    Scoped os.profile a.b (addTimeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 505) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b,8) from .inr (.inr (by have cell := g.countCell.read;rw [stageBase] at cell;exact cell))))) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
