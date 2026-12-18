import Proofs.QuicDerTimeRISCV64YearRead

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

variable {n : Nat} {y : Address}

def badYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 166,2,[]⟩,
   ⟨b.entry + 168,4,[]⟩]

theorem badYear (e : Loaded load a) (c : YearReg a s n y 166) :
    ∃ t, Runs a (badYearLog a.b) s t ∧ YearReg a t n y (if y = (-1 : Address) then 440 else 172) := by
  have h := c.fields.live
  have p : At (a := a) load s 166 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u := regStep load.actualEntry 166 s 5 (-1)
  change At (a := a) load u 168 at m
  have source : HasWord u 18 (y) := c.year.regKeep (by decide)
  have imm : HasWord u 5 ((-1 : Address)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 18) (rhs := 5) (target := 440)
    .eq 272 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide (y = (-1 : Address)) = decide (y = (-1 : Address)) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (badYearLog a.b) s (if y = (-1 : Address) then
      jumpStep load.actualEntry 168 u (address load.actualEntry 440) else skipStep load.actualEntry 168 u) := by
    unfold badYearLog
    rw [e.link.current]
    exact path
  by_cases take : y = (-1 : Address)
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.tag).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.tag).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)

theorem badYearScope (e : Loaded load a) :
    Scoped .linuxRV a.b (badYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 166) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def shortYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 172,4,[]⟩,
   ⟨b.entry + 174,4,[]⟩]

theorem shortYear (e : Loaded load a) (c : YearReg a s n y 172) :
    ∃ t, Runs a (shortYearLog a.b) s t ∧ YearReg a t n y (if (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64) then 194 else 178) := by
  have h := c.fields.live
  have p : At (a := a) load s 172 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (23) rfl
  let u := regStep load.actualEntry 172 s 5 (23)
  change At (a := a) load u 174 at m
  have source : HasWord u 21 ((BitVec.ofNat 64 a.input.tag.toNat)) := c.tag.regKeep (by decide)
  have imm : HasWord u 5 ((23#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 21) (rhs := 5) (target := 194)
    .ne 20 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64)) = decide ((BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64)) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (shortYearLog a.b) s (if (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64) then
      jumpStep load.actualEntry 174 u (address load.actualEntry 194) else skipStep load.actualEntry 174 u) := by
    unfold shortYearLog
    rw [e.link.current]
    exact path
  by_cases take : (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64)
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.tag).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.tag).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)

theorem shortYearScope (e : Loaded load a) :
    Scoped .linuxRV a.b (shortYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 174) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def centuryLog (b : Buffers) : List Event :=
  [⟨b.entry + 178,4,[]⟩,
   ⟨b.entry + 182,4,[]⟩]

theorem century (e : Loaded load a) (c : YearReg a s n y 178) :
    ∃ t, Runs a (centuryLog a.b) s t ∧ YearReg a t n y (if 50 ≤ y.toNat then 190 else 186) := by
  have h := c.fields.live
  have p : At (a := a) load s 178 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (50) rfl
  let u := regStep load.actualEntry 178 s 5 (50)
  change At (a := a) load u 182 at m
  have source : HasWord u 18 (y) := c.year.regKeep (by decide)
  have imm : HasWord u 5 ((50#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 18) (rhs := 5) (target := 190)
    .ge 8 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((50#64).toNat ≤ y.toNat) = decide (50 ≤ y.toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (centuryLog a.b) s (if 50 ≤ y.toNat then
      jumpStep load.actualEntry 182 u (address load.actualEntry 190) else skipStep load.actualEntry 182 u) := by
    unfold centuryLog
    rw [e.link.current]
    exact path
  by_cases take : 50 ≤ y.toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.tag).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.tag).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)

theorem centuryScope (e : Loaded load a) :
    Scoped .linuxRV a.b (centuryLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 178) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 182) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def zeroYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 194,4,[]⟩]

theorem zeroYear (e : Loaded load a) (c : YearReg a s n y 194) :
    ∃ t, Runs a (zeroYearLog a.b) s t ∧ YearReg a t n y (if y = 0#64 then 440 else 198) := by
  have h := c.fields.live
  have p : At (a := a) load s 194 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 18) (rhs := 0) (target := 440)
    .eq 246 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    c.year rfl rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide (y = 0#64) = decide (y = 0#64) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (zeroYearLog a.b) s (if y = 0#64 then
      jumpStep load.actualEntry 194 s (address load.actualEntry 440) else skipStep load.actualEntry 194 s) := by
    unfold zeroYearLog
    rw [e.link.current]
    exact path
  by_cases take : y = 0#64
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (h.stack) (by decide) (by decide)
    · exact jump_keeps (h.out) (by decide) (by decide)
    · exact jump_keeps (c.tag) (by decide) (by decide)
    · exact jump_keeps (c.year) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (h.stack) (by decide) (by decide)
    · exact skip_keeps (h.out) (by decide) (by decide)
    · exact skip_keeps (c.tag) (by decide) (by decide)
    · exact skip_keeps (c.year) (by decide) (by decide)

theorem zeroYearScope (e : Loaded load a) :
    Scoped .linuxRV a.b (zeroYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 194) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
