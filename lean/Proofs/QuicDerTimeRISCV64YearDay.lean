import Proofs.QuicDerTimeRISCV64Era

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

structure InMonth (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  remYr : HasWord s 7 (((shiftedYear a.input n) % 400))
  offsetDays : HasWord s 28 ((((((value a.input n 1) + 9) % 12) * 153 + 2) / 5))
  day : HasWord s 20 ((value a.input n 2))
  clock : HasWord s 21 (clockWord a.input n)

def monthOffsetLog (b : Buffers) : List Event :=
  [⟨b.entry + 350,4,[]⟩,
   ⟨b.entry + 354,4,[]⟩,
   ⟨b.entry + 358,2,[]⟩,
   ⟨b.entry + 360,4,[]⟩,
   ⟨b.entry + 362,4,[]⟩]

theorem monthOffset (e : Loaded load a) (c : InMarch a s n 350) :
    ∃ t, Runs a (monthOffsetLog a.b) s t ∧ InMonth a t n 366 := by
  have h := c.live
  have p113 : At (a := a) load s 350 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r113,p114⟩ := one_addi e p113 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (153) rfl
  let u114 := regStep load.actualEntry 350 s 5 (153)
  change At (a := a) load u114 354 at p114
  have lhs114 : HasWord u114 28 ((((value a.input n 1) + 9) % 12)) := (c.marchMonth).regKeep (by decide)
  have rhs114 : HasWord u114 5 (153) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r114,p115⟩ := one_mul e p114 (by decide) (lhs := 28) (rhs := 5) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs114 rhs114 rfl
  let u115 := regStep load.actualEntry 354 u114 28 ((((value a.input n 1) + 9) % 12) * 153)
  change At (a := a) load u115 358 at p115
  have lhs115 : HasWord u115 28 ((((value a.input n 1) + 9) % 12) * 153) := word_set (n := 28) (validReg _ (by decide)) _
  obtain ⟨r115,p116⟩ := one_addi e p115 (by decide) (src := 28) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs115 (2) rfl
  let u116 := regStep load.actualEntry 358 u115 28 ((((value a.input n 1) + 9) % 12) * 153 + 2)
  change At (a := a) load u116 360 at p116
  obtain ⟨r116,p117⟩ := one_addi e p116 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (5) rfl
  let u117 := regStep load.actualEntry 360 u116 5 (5)
  change At (a := a) load u117 362 at p117
  have lhs117 : HasWord u117 28 ((((value a.input n 1) + 9) % 12) * 153 + 2) := (word_set (n := 28) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs117 : HasWord u117 5 (5) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r117,p118⟩ := one_div e p117 (by decide) (lhs := 28) (rhs := 5) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs117 rhs117 (by decide) rfl
  let u118 := regStep load.actualEntry 362 u117 28 ((((((value a.input n 1) + 9) % 12) * 153 + 2) / 5))
  change At (a := a) load u118 366 at p118
  have path := r113.append (r114.append (r115.append (r116.append (r117))))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u118,?_,⟨?_,h.frame.mem p118.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold monthOffsetLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p118.pc
  · exact (((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((c.era).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((c.remYr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 28) (validReg _ (by decide)) _
  · exact (((((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

theorem monthOffsetScope (e : Loaded load a) :
    Scoped .linuxRV a.b (monthOffsetLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 350) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 354) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 358) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 362) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InYear (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  remYr : HasWord s 7 (((shiftedYear a.input n) % 400))
  yearDay : HasWord s 28 ((dayOfYear (value a.input n 1) (value a.input n 2)))
  clock : HasWord s 21 (clockWord a.input n)

def addDayLog (b : Buffers) : List Event :=
  [⟨b.entry + 366,2,[]⟩,
   ⟨b.entry + 368,4,[]⟩]

theorem addDay (e : Loaded load a) (c : InMonth a s n 366) :
    ∃ t, Runs a (addDayLog a.b) s t ∧ InYear a t n 370 := by
  have h := c.live
  have p118 : At (a := a) load s 366 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs118 : HasWord s 28 ((((((value a.input n 1) + 9) % 12) * 153 + 2) / 5)) := c.offsetDays
  have rhs118 : HasWord s 20 ((value a.input n 2)) := c.day
  obtain ⟨r118,p119⟩ := one_add e p118 (by decide) (lhs := 28) (rhs := 20) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs118 rhs118 rfl
  let u119 := regStep load.actualEntry 366 s 28 ((((((value a.input n 1) + 9) % 12) * 153 + 2) / 5) + (value a.input n 2))
  change At (a := a) load u119 368 at p119
  have lhs119 : HasWord u119 28 ((((((value a.input n 1) + 9) % 12) * 153 + 2) / 5) + (value a.input n 2)) := word_set (n := 28) (validReg _ (by decide)) _
  obtain ⟨r119,p120⟩ := one_addi e p119 (by decide) (src := 28) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs119 (-1) rfl
  have eq : dayOfYear (value a.input n 1) (value a.input n 2) =
      (((value a.input n 1 + 9) % 12 * 153 + 2) / 5 + value a.input n 2) +
        sign_extend (m := 64) (-1 : BitVec 12) := by
    rw [dayOfYear,BitVec.sub_eq_add_neg];rfl
  rw [←eq] at r119 p120
  let u120 := regStep load.actualEntry 368 u119 28 ((dayOfYear (value a.input n 1) (value a.input n 2)))
  change At (a := a) load u120 370 at p120
  have path := r118.append (r119)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u120,?_,⟨?_,h.frame.mem p120.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ⟩
  · unfold addDayLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p120.pc
  · exact ((h.stack).regKeep (by decide)).regKeep (by decide)
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((c.era).regKeep (by decide)).regKeep (by decide)
  · exact ((c.remYr).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 28) (validReg _ (by decide)) _
  · exact ((c.clock).regKeep (by decide)).regKeep (by decide)

theorem addDayScope (e : Loaded load a) :
    Scoped .linuxRV a.b (addDayLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 366) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
