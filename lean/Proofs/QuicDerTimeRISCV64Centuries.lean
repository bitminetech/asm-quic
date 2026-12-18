import Proofs.QuicDerTimeRISCV64DayLimit

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

structure CenturyRegs (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  quot : HasWord s 7 ((yearWord a.input n))
  rest : HasWord s 6 ((yearWord a.input n) % 100#64)
  divisor : HasWord s 5 (100#64)

structure Selected (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  selected : HasWord s 7 ((selectYear (yearWord a.input n)))

def centuriesLog (b : Buffers) : List Event :=
  [⟨b.entry + 238,4,[]⟩,
   ⟨b.entry + 242,4,[]⟩,
   ⟨b.entry + 246,2,[]⟩]

theorem centuries (e : Loaded load a) (c : DateReg a s n 238) :
    ∃ t, Runs a (centuriesLog a.b) s t ∧ CenturyRegs a t n 248 := by
  have h := c.fields.live
  have p79 : At (a := a) load s 238 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r79,p80⟩ := one_addi e p79 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (100) rfl
  let u80 := regStep load.actualEntry 238 s 5 (100#64)
  change At (a := a) load u80 242 at p80
  have lhs80 : HasWord u80 18 (yearWord a.input n) := (c.year).regKeep (by decide)
  have rhs80 : HasWord u80 5 (100#64) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r80,p81⟩ := one_rem e p80 (by decide) (lhs := 18) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs80 rhs80 (by decide) rfl
  let u81 := regStep load.actualEntry 242 u80 6 ((yearWord a.input n) % 100#64)
  change At (a := a) load u81 246 at p81
  have rhs81 : HasWord u81 18 (yearWord a.input n) := ((c.year).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r81,p82⟩ := one_add e p81 (by decide) (lhs := 0) (rhs := 18) (dst := 7)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rhs81 rfl
  rw [BitVec.zero_add] at r81 p82
  let u82 := regStep load.actualEntry 246 u81 7 ((yearWord a.input n))
  change At (a := a) load u82 248 at p82
  have path := r79.append (r80.append (r81))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u82,?_,⟨⟨?_,h.frame.mem p82.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold centuriesLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p82.pc
  · exact (((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.year).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.month).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 7) (validReg _ (by decide)) _
  · exact (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  · exact ((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)

theorem centuriesScope (e : Loaded load a) :
    Scoped .linuxRV a.b (centuriesLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 238) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 242) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 246) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def notCenturyLog (b : Buffers) : List Event :=
  [⟨b.entry + 248,4,[]⟩]

theorem notCentury (e : Loaded load a) (c : CenturyRegs a s n 248) :
    ∃ t, Runs a (notCenturyLog a.b) s t ∧ CenturyRegs a t n (if ((yearWord a.input n) % 100#64) ≠ (0#64) then 256 else 252) := by
  have h := c.fields.live
  have p : At (a := a) load s 248 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 6) (rhs := 0) (target := 256)
    .ne 8 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    c.rest rfl rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide (((yearWord a.input n) % 100#64) ≠ (0#64)) = decide (((yearWord a.input n) % 100#64) ≠ (0#64)) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (notCenturyLog a.b) s (if ((yearWord a.input n) % 100#64) ≠ (0#64) then
      jumpStep load.actualEntry 248 s (address load.actualEntry 256) else skipStep load.actualEntry 248 s) := by
    unfold notCenturyLog
    rw [e.link.current]
    exact path
  by_cases take : ((yearWord a.input n) % 100#64) ≠ (0#64)
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (h.stack) (by decide) (by decide)
    · exact jump_keeps (h.out) (by decide) (by decide)
    · exact jump_keeps (c.year) (by decide) (by decide)
    · exact jump_keeps (c.month) (by decide) (by decide)
    · exact jump_keeps (c.day) (by decide) (by decide)
    · exact jump_keeps (c.quot) (by decide) (by decide)
    · exact jump_keeps (c.rest) (by decide) (by decide)
    · exact jump_keeps (c.divisor) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (h.stack) (by decide) (by decide)
    · exact skip_keeps (h.out) (by decide) (by decide)
    · exact skip_keeps (c.year) (by decide) (by decide)
    · exact skip_keeps (c.month) (by decide) (by decide)
    · exact skip_keeps (c.day) (by decide) (by decide)
    · exact skip_keeps (c.quot) (by decide) (by decide)
    · exact skip_keeps (c.rest) (by decide) (by decide)
    · exact skip_keeps (c.divisor) (by decide) (by decide)

theorem notCenturyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (notCenturyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def centuryDivLog (b : Buffers) : List Event :=
  [⟨b.entry + 252,4,[]⟩]

theorem centuryDiv (e : Loaded load a) (c : CenturyRegs a s n 252)
    (eq : yearWord a.input n % 100#64 = 0#64) :
    ∃ t, Runs a (centuryDivLog a.b) s t ∧ Selected a t n 256 := by
  have h := c.fields.live
  have p83 : At (a := a) load s 252 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs83 : HasWord s 18 (yearWord a.input n) := c.year
  have rhs83 : HasWord s 5 (100#64) := c.divisor
  obtain ⟨r83,p84⟩ := one_div e p83 (by decide) (lhs := 18) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs83 rhs83 (by decide) rfl
  let u84 := regStep load.actualEntry 252 s 7 ((yearWord a.input n) / 100#64)
  change At (a := a) load u84 256 at p84
  have path := r83
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u84,?_,⟨⟨?_,h.frame.mem p84.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_ ,?_ ,?_ ,?_ ⟩
  · unfold centuryDivLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p84.pc
  · exact (h.stack).regKeep (by decide)
  · exact (h.out).regKeep (by decide)
  · exact (c.year).regKeep (by decide)
  · exact (c.month).regKeep (by decide)
  · exact (c.day).regKeep (by decide)
  · rw [selectYear,if_pos eq]
    exact word_set (n := 7) (validReg _ (by decide)) _

theorem centuryDivScope (e : Loaded load a) :
    Scoped .linuxRV a.b (centuryDivLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
