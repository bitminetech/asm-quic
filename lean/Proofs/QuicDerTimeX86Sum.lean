import Proofs.QuicDerTimeCivil
import Proofs.QuicDerTimeX86Validation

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

structure WithTime (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def sumLog (b : Buffers) : List Event :=
  [⟨b.entry + 359,7,[]⟩,
   ⟨b.entry + 366,4,[]⟩,
   ⟨b.entry + 370,3,[]⟩,
   ⟨b.entry + 373,3,[]⟩,
   ⟨b.entry + 376,4,[(.write,frameBase b,8)]⟩]

theorem sumTime (e : Loaded load a) (c : ClockRegs a s n 359) :
    ∃ t, Runs a (sumLog a.b) s t ∧ WithTime a t n 380 := by
  have h := c.fields.live
  have p := h.atPC
  let u92 := op4869c0100e0000 s
  have r91 := site91 e p
  have p92 : At a u92 366 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u93 := op486bd23c u92
  have r92 := site92 e p92
  have p93 : At a u93 370 := by
    refine ⟨?_,p92.live,p92.frame⟩
    change u92.rip + 4 = _
    rw [p92.pc,BitVec.add_assoc]
    rfl
  let u94 := op4801d0 u93
  have r93 := site93 e p93
  have p94 : At a u94 373 := by
    refine ⟨?_,p93.live,p93.frame⟩
    change u93.rip + 3 = _
    rw [p93.pc,BitVec.add_assoc]
    rfl
  let u95 := op4801c8 u94
  have r94 := site94 e p94
  have p95 : At a u95 376 := by
    refine ⟨?_,p94.live,p94.frame⟩
    change u94.rip + 3 = _
    rw [p94.pc,BitVec.add_assoc]
    rfl
  have run := r91.append (r92.append (r93.append (r94)))
  simp only [observe,p.pc,p92.pc,p93.pc,p94.pc,List.cons_append,List.nil_append] at run
  have time : u95.regs.rax = clockWord a.input n := by
    change (Value.imulPair .q s.regs.rax 3600).1 + (Value.imulPair .q s.regs.rdx 60).1 +
      s.regs.rcx = _
    rw [scaled,scaled,c.hour,c.minute,c.second];rfl
  let t := op48890424 u95
  have path := site95 e p95
  have sp : u95.regs.rsp = frameBase a.b := h.stack
  simp only [observe,p95.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,sp] at path
  have slot := e.geometry.countCell
  have addr : u95.regs.rsp+0#64 = a.b.stage os.profile := by rw [BitVec.add_zero,sp,stageBase]
  obtain ⟨f,mem⟩ := store_at e p95.frame (t := t) (w := clockWord a.input n) (.inr slot.write)
    (by rw [←time,←addr];rfl)
  refine ⟨t,run.append path,⟨⟨?_,p95.live,f⟩,sp,?_,h.ambient⟩,c.year,c.month,c.day,?_⟩
  · change u95.rip+4 = _
    rw [p95.pc,BitVec.add_assoc];rfl
  · rw [mem]
    exact bank_update e h.bank (Work.count _ _ _).localChange
  · rw [mem,stageBase]
    exact wordWritten _ _ _

theorem sumScope (e : Loaded load a) :
    Scoped os.profile a.b (sumLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 359) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 366) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 370) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 373) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b,8) from .inr (by have c := g.countCell.write;rw [stageBase] at c;exact c)))) ?_
  exact Scoped.empty

end Quic.DerTime.X86_64
