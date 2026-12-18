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

structure IndexedDate (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  index : HasWord s 5 (((value a.input n 1) - 1#64))

theorem IndexedDate.date {off : Nat} (c : IndexedDate a s n off) : DateReg a s n off :=
  ⟨c.fields,c.year,c.month,c.day⟩

def monthIndexLog (b : Buffers) : List Event :=
  [⟨b.entry + 202,4,[]⟩]

theorem monthIndex (e : Loaded load a) (c : DateReg a s n 202) :
    ∃ t, Runs a (monthIndexLog a.b) s t ∧ IndexedDate a t n 206 := by
  have h := c.fields.live
  have p : At (a := a) load s 202 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,f⟩ := one_addi e p (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.month (-1) rfl
  have eq : value a.input n 1 + sign_extend (m := 64) (-1 : BitVec 12) =
      value a.input n 1 - 1#64 := by rw [BitVec.sub_eq_add_neg];rfl
  rw [eq] at r f
  let u := regStep load.actualEntry 202 s 5 (value a.input n 1 - 1#64)
  change At (a := a) load u 206 at f
  simp only [observe,e.width] at r
  refine ⟨u,?_,⟨⟨?_,h.frame.mem f.frame rfl,h.stack.regKeep (by decide),h.bank,
    h.out.regKeep (by decide)⟩,c.fields.data⟩,c.year.regKeep (by decide),c.month.regKeep (by decide),
    c.day.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  · unfold monthIndexLog
    rw [e.link.current];exact r
  · rw [e.link.current];exact f.pc

theorem monthIndexScope (e : Loaded load a) :
    Scoped .linuxRV a.b (monthIndexLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 202) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def monthRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 206,2,[]⟩,
   ⟨b.entry + 208,4,[]⟩]

theorem monthRange (e : Loaded load a) (c : IndexedDate a s n 206) :
    ∃ t, Runs a (monthRangeLog a.b) s t ∧ IndexedDate a t n (if 11 < ((value a.input n 1) - 1#64).toNat then 440 else 212) := by
  have h := c.fields.live
  have p : At (a := a) load s 206 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 6) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (11) rfl
  let u := regStep load.actualEntry 206 s 6 (11)
  change At (a := a) load u 208 at m
  have source : HasWord u 5 (((value a.input n 1) - 1#64)) := c.index.regKeep (by decide)
  have imm : HasWord u 6 ((11#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_bltu e m (by decide) (lhs := 6) (rhs := 5) (target := 440)
    232 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    imm source rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((11#64).toNat < ((value a.input n 1) - 1#64).toNat) = decide (11 < ((value a.input n 1) - 1#64).toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (monthRangeLog a.b) s (if 11 < ((value a.input n 1) - 1#64).toNat then
      jumpStep load.actualEntry 208 u (address load.actualEntry 440) else skipStep load.actualEntry 208 u) := by
    unfold monthRangeLog
    rw [e.link.current]
    exact path
  by_cases take : 11 < ((value a.input n 1) - 1#64).toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.index).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.index).regKeep (by decide)) (by decide) (by decide)

theorem monthRangeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (monthRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def noDayLog (b : Buffers) : List Event :=
  [⟨b.entry + 212,4,[]⟩]

theorem noDay (e : Loaded load a) (c : DateReg a s n 212) :
    ∃ t, Runs a (noDayLog a.b) s t ∧ DateReg a t n (if (value a.input n 2) = 0#64 then 440 else 216) := by
  have h := c.fields.live
  have p : At (a := a) load s 212 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 20) (rhs := 0) (target := 440)
    .eq 228 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    c.day rfl rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((value a.input n 2) = 0#64) = decide ((value a.input n 2) = 0#64) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (noDayLog a.b) s (if (value a.input n 2) = 0#64 then
      jumpStep load.actualEntry 212 s (address load.actualEntry 440) else skipStep load.actualEntry 212 s) := by
    unfold noDayLog
    rw [e.link.current]
    exact path
  by_cases take : (value a.input n 2) = 0#64
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (h.stack) (by decide) (by decide)
    · exact jump_keeps (h.out) (by decide) (by decide)
    · exact jump_keeps (c.year) (by decide) (by decide)
    · exact jump_keeps (c.month) (by decide) (by decide)
    · exact jump_keeps (c.day) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (h.stack) (by decide) (by decide)
    · exact skip_keeps (h.out) (by decide) (by decide)
    · exact skip_keeps (c.year) (by decide) (by decide)
    · exact skip_keeps (c.month) (by decide) (by decide)
    · exact skip_keeps (c.day) (by decide) (by decide)

theorem noDayScope (e : Loaded load a) :
    Scoped .linuxRV a.b (noDayLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def isFebLog (b : Buffers) : List Event :=
  [⟨b.entry + 216,4,[]⟩,
   ⟨b.entry + 218,4,[]⟩]

theorem isFeb (e : Loaded load a) (c : DateReg a s n 216) :
    ∃ t, Runs a (isFebLog a.b) s t ∧ DateReg a t n (if (value a.input n 1) = (2#64) then 238 else 222) := by
  have h := c.fields.live
  have p : At (a := a) load s 216 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (2) rfl
  let u := regStep load.actualEntry 216 s 5 (2)
  change At (a := a) load u 218 at m
  have source : HasWord u 19 ((value a.input n 1)) := c.month.regKeep (by decide)
  have imm : HasWord u 5 ((2#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 19) (rhs := 5) (target := 238)
    .eq 20 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((value a.input n 1) = (2#64)) = decide ((value a.input n 1) = (2#64)) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (isFebLog a.b) s (if (value a.input n 1) = (2#64) then
      jumpStep load.actualEntry 218 u (address load.actualEntry 238) else skipStep load.actualEntry 218 u) := by
    unfold isFebLog
    rw [e.link.current]
    exact path
  by_cases take : (value a.input n 1) = (2#64)
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)

theorem isFebScope (e : Loaded load a) :
    Scoped .linuxRV a.b (isFebLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 218) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
