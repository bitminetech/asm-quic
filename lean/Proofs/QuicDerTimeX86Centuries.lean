import Proofs.QuicDerTimeX86DayLimit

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

structure CenturyRegs (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  quot : s.regs.rax = (yearWord a.input n) / 100#64
  rest : s.regs.rdx = (yearWord a.input n) % 100#64

structure Selected (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  selected : s.regs.rax = (selectYear (yearWord a.input n))

def centuriesLog (b : Buffers) : List Event :=
  [⟨b.entry + 271,3,[]⟩,
   ⟨b.entry + 274,2,[]⟩,
   ⟨b.entry + 276,5,[]⟩,
   ⟨b.entry + 281,3,[]⟩]

theorem centuries (e : Loaded load a) (c : DateReg a s n 271) :
    ∃ t, Runs a (centuriesLog a.b) s t ∧ CenturyRegs a t n 284 := by
  have div : Value.divPairU .q 0 s.regs.rbp 100#64 =
      some (s.regs.rbp / 100#64,s.regs.rbp % 100#64) := divideLow _ _ (by decide)
  have h := c.fields.live
  have p := h.atPC
  let u71 := op4889e8 s
  have r70 := site70 e p
  have p71 : At a u71 274 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u72 := op31d2 u71
  have r71 := site71 e p71
  have p72 : At a u72 276 := by
    refine ⟨?_,p71.live,p71.frame⟩
    change u71.rip + 2 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  let u73 := opb964000000 u72
  have r72 := site72 e p72
  have p73 : At a u73 281 := by
    refine ⟨?_,p72.live,p72.frame⟩
    change u72.rip + 5 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl
  let u74 := op48f7f1 u73
  have r73 := site73 e p73 ⟨_,div⟩
  have p74 : At a u74 284 := by
    refine ⟨?_,p73.live,p73.frame⟩
    change u73.rip + 3 = _
    rw [p73.pc,BitVec.add_assoc]
    rfl
  have run := r70.append (r71.append (r72.append (r73)))
  simp only [observe,p.pc,p71.pc,p72.pc,p73.pc,List.cons_append,List.nil_append] at run
  refine ⟨u74,run,⟨⟨⟨p74.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,?_,?_⟩
  · change ((Value.divPairU .q 0 s.regs.rbp 100#64).getD (0,0)).1 = _
    rw [div,c.year];rfl
  · change ((Value.divPairU .q 0 s.regs.rbp 100#64).getD (0,0)).2 = _
    rw [div,c.year];rfl

theorem centuriesScope (e : Loaded load a) :
    Scoped os.profile a.b (centuriesLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 271) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 274) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 276) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 281) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def selectLog (b : Buffers) : List Event :=
  [⟨b.entry + 284,3,[]⟩,
   ⟨b.entry + 287,4,[]⟩]

theorem selectBase (e : Loaded load a) (c : CenturyRegs a s n 284) :
    ∃ t, Runs a (selectLog a.b) s t ∧ Selected a t n 291 := by
  have h := c.fields.live
  have p := h.atPC
  let u75 := op4885d2 s
  have r74 := site74 e p
  have p75 : At a u75 287 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u76 := op480f45c5 u75
  have r75 := site75 e p75
  have p76 : At a u76 291 := by
    refine ⟨?_,p75.live,p75.frame⟩
    change u75.rip + 4 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  have run := r74.append (r75)
  simp only [observe,p.pc,p75.pc,List.cons_append,List.nil_append] at run
  refine ⟨u76,run,⟨⟨⟨p76.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  have flag : Cc.ne.eval (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags) =
      decide (s.regs.rdx ≠ 0#64) := by
    change (!Cc.e.eval (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)) = _
    rw [testZero]
    exact decide_not.symm
  change (if Cc.ne.eval (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags) then s.regs.rbp else s.regs.rax) = _
  rw [flag,c.rest,c.year,c.quot]
  simp only [selectYear,decide_eq_true_eq,ne_eq,ite_not]

theorem selectScope (e : Loaded load a) :
    Scoped os.profile a.b (selectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 284) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 287) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
