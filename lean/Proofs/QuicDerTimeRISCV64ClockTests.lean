import Proofs.QuicDerTimeRISCV64CalendarLoads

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

structure TimedRegs (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  hour : HasWord s 5 ((value a.input n 3))
  minute : HasWord s 6 ((value a.input n 4))
  second : HasWord s 7 ((value a.input n 5))
  limit : HasWord s 28 (59#64)

theorem TimedRegs.clock {off : Nat} (c : TimedRegs a s n off) : ClockRegs a s n off :=
  ⟨c.fields,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

def hourRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 276,4,[]⟩,
   ⟨b.entry + 278,4,[]⟩]

theorem hourRange (e : Loaded load a) (c : ClockRegs a s n 276) :
    ∃ t, Runs a (hourRangeLog a.b) s t ∧ ClockRegs a t n (if 23 < (value a.input n 3).toNat then 440 else 282) := by
  have h := c.fields.live
  have p : At (a := a) load s 276 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 28) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (23) rfl
  let u := regStep load.actualEntry 276 s 28 (23)
  change At (a := a) load u 278 at m
  have source : HasWord u 5 ((value a.input n 3)) := c.hour.regKeep (by decide)
  have imm : HasWord u 28 ((23#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_bltu e m (by decide) (lhs := 28) (rhs := 5) (target := 440)
    162 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    imm source rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((23#64).toNat < (value a.input n 3).toNat) = decide (23 < (value a.input n 3).toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (hourRangeLog a.b) s (if 23 < (value a.input n 3).toNat then
      jumpStep load.actualEntry 278 u (address load.actualEntry 440) else skipStep load.actualEntry 278 u) := by
    unfold hourRangeLog
    rw [e.link.current]
    exact path
  by_cases take : 23 < (value a.input n 3).toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.hour).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.minute).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.second).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.hour).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.minute).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.second).regKeep (by decide)) (by decide) (by decide)

theorem hourRangeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (hourRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 278) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def minuteRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 282,4,[]⟩,
   ⟨b.entry + 286,4,[]⟩]

theorem minuteRange (e : Loaded load a) (c : ClockRegs a s n 282) :
    ∃ t, Runs a (minuteRangeLog a.b) s t ∧ TimedRegs a t n (if 59 < (value a.input n 4).toNat then 440 else 290) := by
  have h := c.fields.live
  have p : At (a := a) load s 282 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 28) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (59) rfl
  let u := regStep load.actualEntry 282 s 28 (59)
  change At (a := a) load u 286 at m
  have source : HasWord u 6 ((value a.input n 4)) := c.minute.regKeep (by decide)
  have imm : HasWord u 28 ((59#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_bltu e m (by decide) (lhs := 28) (rhs := 6) (target := 440)
    154 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    imm source rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((59#64).toNat < (value a.input n 4).toNat) = decide (59 < (value a.input n 4).toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (minuteRangeLog a.b) s (if 59 < (value a.input n 4).toNat then
      jumpStep load.actualEntry 286 u (address load.actualEntry 440) else skipStep load.actualEntry 286 u) := by
    unfold minuteRangeLog
    rw [e.link.current]
    exact path
  by_cases take : 59 < (value a.input n 4).toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.hour).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.minute).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.second).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps imm (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.hour).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.minute).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.second).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps imm (by decide) (by decide)

theorem minuteRangeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (minuteRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 282) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 286) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def secondRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 290,4,[]⟩]

theorem secondRange (e : Loaded load a) (c : TimedRegs a s n 290) :
    ∃ t, Runs a (secondRangeLog a.b) s t ∧ TimedRegs a t n (if 59 < (value a.input n 5).toNat then 440 else 294) := by
  have h := c.fields.live
  have p : At (a := a) load s 290 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_bltu e p (by decide) (lhs := 28) (rhs := 7) (target := 440)
    150 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.limit c.second rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((59#64).toNat < (value a.input n 5).toNat) = decide (59 < (value a.input n 5).toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (secondRangeLog a.b) s (if 59 < (value a.input n 5).toNat then
      jumpStep load.actualEntry 290 s (address load.actualEntry 440) else skipStep load.actualEntry 290 s) := by
    unfold secondRangeLog
    rw [e.link.current]
    exact path
  by_cases take : 59 < (value a.input n 5).toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (h.stack) (by decide) (by decide)
    · exact jump_keeps (h.out) (by decide) (by decide)
    · exact jump_keeps (c.year) (by decide) (by decide)
    · exact jump_keeps (c.month) (by decide) (by decide)
    · exact jump_keeps (c.day) (by decide) (by decide)
    · exact jump_keeps (c.hour) (by decide) (by decide)
    · exact jump_keeps (c.minute) (by decide) (by decide)
    · exact jump_keeps (c.second) (by decide) (by decide)
    · exact jump_keeps (c.limit) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (h.stack) (by decide) (by decide)
    · exact skip_keeps (h.out) (by decide) (by decide)
    · exact skip_keeps (c.year) (by decide) (by decide)
    · exact skip_keeps (c.month) (by decide) (by decide)
    · exact skip_keeps (c.day) (by decide) (by decide)
    · exact skip_keeps (c.hour) (by decide) (by decide)
    · exact skip_keeps (c.minute) (by decide) (by decide)
    · exact skip_keeps (c.second) (by decide) (by decide)
    · exact skip_keeps (c.limit) (by decide) (by decide)

theorem secondRangeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (secondRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 290) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
