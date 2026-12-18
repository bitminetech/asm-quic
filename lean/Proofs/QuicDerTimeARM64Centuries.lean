import Proofs.QuicDerTimeARM64DayLimit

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

structure CenturyRegs (a : Invocation os) (s : State) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  quot : reg s 10 = (yearWord a.input n) / 100#64
  rest : reg s 11 = (yearWord a.input n) % 100#64

structure Selected (a : Invocation os) (s : State) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  selected : reg s 10 = (selectYear (yearWord a.input n))

def centuriesLog (b : Buffers) : List Event :=
  [⟨b.entry + 280,4,[]⟩,
   ⟨b.entry + 284,4,[]⟩,
   ⟨b.entry + 288,4,[]⟩]

theorem centuries (e : Loaded load a) (c : DateReg a s n 280) :
    ∃ t, Runs a (centuriesLog a.b) s t ∧ CenturyRegs a t n 292 := by
  have h := c.fields.live
  have p := h.atPC
  let u71 := opd2800c89 s
  have r70 := site70 e p
  have p71 : At a u71 284 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u72 := op9ac90a8a u71
  have r71 := site71 e p71
  have p72 : At a u72 288 := by
    refine ⟨?_,p71.live,p71.frame⟩
    change u71.pc + 4 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  let u73 := op9b09d14b u72
  have r72 := site72 e p72
  have p73 : At a u73 292 := by
    refine ⟨?_,p72.live,p72.frame⟩
    change u72.pc + 4 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl
  have run := r70.append (r71.append (r72))
  refine ⟨u73,run,⟨⟨⟨p73.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,?_,?_⟩
  · change (if (100#64 == 0) then 0 else reg s 20 / 100#64) = _
    rw [c.year];rfl
  · change reg s 20 - (if (100#64 == 0) then 0 else reg s 20 / 100#64) * 100#64 = _
    rw [c.year]
    exact remainder _ _

theorem centuriesScope (e : Loaded load a) :
    Scoped os.profile a.b (centuriesLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 280) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 284) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 288) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def selectLog (b : Buffers) : List Event :=
  [⟨b.entry + 292,4,[]⟩,
   ⟨b.entry + 296,4,[]⟩]

theorem selectBase (e : Loaded load a) (c : CenturyRegs a s n 292) :
    ∃ t, Runs a (selectLog a.b) s t ∧ Selected a t n 300 := by
  have h := c.fields.live
  have p := h.atPC
  let u74 := opf100017f s
  have r73 := site73 e p
  have p74 : At a u74 296 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u75 := op9a94014a u74
  have r74 := site74 e p74
  have p75 : At a u75 300 := by
    refine ⟨?_,p74.live,p74.frame⟩
    change u74.pc + 4 = _
    rw [p74.pc,BitVec.add_assoc]
    rfl
  have run := r73.append (r74)
  refine ⟨u75,run,⟨⟨⟨p75.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  change (if ConditionHolds .EQ (AddWithCarry64 (reg s 11) (~~~0#64) true).2 then
    reg s 10 else reg s 20) = _
  rw [sameWord,c.rest,c.quot,c.year]
  simp only [selectYear,decide_eq_true_eq]

theorem selectScope (e : Loaded load a) :
    Scoped os.profile a.b (selectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 292) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
