import Proofs.QuicDerTimeRISCV64YearDay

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

structure WithPartial (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  remYr : HasWord s 7 (((shiftedYear a.input n) % 400))
  yearDay : HasWord s 28 ((dayOfYear (value a.input n 1) (value a.input n 2)))
  clock : HasWord s 21 (clockWord a.input n)
  partialDays : HasWord s 29 ((((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2)))

def partialCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 370,4,[]⟩,
   ⟨b.entry + 374,4,[]⟩,
   ⟨b.entry + 378,4,[]⟩,
   ⟨b.entry + 382,2,[]⟩]

theorem partialCount (e : Loaded load a) (c : InYear a s n 370) :
    ∃ t, Runs a (partialCountLog a.b) s t ∧ WithPartial a t n 384 := by
  have h := c.live
  have p120 : At (a := a) load s 370 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r120,p121⟩ := one_addi e p120 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (365) rfl
  let u121 := regStep load.actualEntry 370 s 5 (365)
  change At (a := a) load u121 374 at p121
  have lhs121 : HasWord u121 7 (((shiftedYear a.input n) % 400)) := (c.remYr).regKeep (by decide)
  have rhs121 : HasWord u121 5 (365) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r121,p122⟩ := one_mul e p121 (by decide) (lhs := 7) (rhs := 5) (dst := 29)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs121 rhs121 rfl
  let u122 := regStep load.actualEntry 374 u121 29 (((shiftedYear a.input n) % 400) * 365)
  change At (a := a) load u122 378 at p122
  have lhs122 : HasWord u122 7 (((shiftedYear a.input n) % 400)) := ((c.remYr).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r122,p123⟩ := one_srli e p122 (by decide) (src := 7) (dst := 30)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs122 (2) rfl
  let u123 := regStep load.actualEntry 378 u122 30 (((shiftedYear a.input n) % 400) >>> 2)
  change At (a := a) load u123 382 at p123
  have lhs123 : HasWord u123 29 (((shiftedYear a.input n) % 400) * 365) := (word_set (n := 29) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs123 : HasWord u123 30 (((shiftedYear a.input n) % 400) >>> 2) := word_set (n := 30) (validReg _ (by decide)) _
  obtain ⟨r123,p124⟩ := one_add e p123 (by decide) (lhs := 29) (rhs := 30) (dst := 29)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs123 rhs123 rfl
  let u124 := regStep load.actualEntry 382 u123 29 ((((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2)))
  change At (a := a) load u124 384 at p124
  have path := r120.append (r121.append (r122.append (r123)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u124,?_,⟨?_,h.frame.mem p124.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold partialCountLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p124.pc
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.era).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.remYr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.yearDay).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 29) (validReg _ (by decide)) _

theorem partialCountScope (e : Loaded load a) :
    Scoped .linuxRV a.b (partialCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 370) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 374) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 378) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 382) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure WithCenturies (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  yearDay : HasWord s 28 ((dayOfYear (value a.input n 1) (value a.input n 2)))
  clock : HasWord s 21 (clockWord a.input n)
  partialDays : HasWord s 29 ((((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2)))
  centuries : HasWord s 30 ((((shiftedYear a.input n) % 400) / 100))

def centuryCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 384,4,[]⟩,
   ⟨b.entry + 388,4,[]⟩]

theorem centuryCount (e : Loaded load a) (c : WithPartial a s n 384) :
    ∃ t, Runs a (centuryCountLog a.b) s t ∧ WithCenturies a t n 392 := by
  have h := c.live
  have p124 : At (a := a) load s 384 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r124,p125⟩ := one_addi e p124 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (100) rfl
  let u125 := regStep load.actualEntry 384 s 5 (100)
  change At (a := a) load u125 388 at p125
  have lhs125 : HasWord u125 7 (((shiftedYear a.input n) % 400)) := (c.remYr).regKeep (by decide)
  have rhs125 : HasWord u125 5 (100) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r125,p126⟩ := one_div e p125 (by decide) (lhs := 7) (rhs := 5) (dst := 30)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs125 rhs125 (by decide) rfl
  let u126 := regStep load.actualEntry 388 u125 30 ((((shiftedYear a.input n) % 400) / 100))
  change At (a := a) load u126 392 at p126
  have path := r124.append (r125)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u126,?_,⟨?_,h.frame.mem p126.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold centuryCountLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p126.pc
  · exact ((h.stack).regKeep (by decide)).regKeep (by decide)
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((c.era).regKeep (by decide)).regKeep (by decide)
  · exact ((c.yearDay).regKeep (by decide)).regKeep (by decide)
  · exact ((c.clock).regKeep (by decide)).regKeep (by decide)
  · exact ((c.partialDays).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 30) (validReg _ (by decide)) _

theorem centuryCountScope (e : Loaded load a) :
    Scoped .linuxRV a.b (centuryCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 384) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure WithElapsed (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  elapsed : HasWord s 29 ((yearDays ((shiftedYear a.input n) % 400) + (dayOfYear (value a.input n 1) (value a.input n 2))))
  clock : HasWord s 21 (clockWord a.input n)

def elapsedDaysLog (b : Buffers) : List Event :=
  [⟨b.entry + 392,4,[]⟩,
   ⟨b.entry + 396,4,[]⟩]

theorem elapsedDays (e : Loaded load a) (c : WithCenturies a s n 392) :
    ∃ t, Runs a (elapsedDaysLog a.b) s t ∧ WithElapsed a t n 398 := by
  have h := c.live
  have p126 : At (a := a) load s 392 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs126 : HasWord s 29 ((((shiftedYear a.input n) % 400) * 365 + (((shiftedYear a.input n) % 400) >>> 2))) := c.partialDays
  have rhs126 : HasWord s 30 ((((shiftedYear a.input n) % 400) / 100)) := c.centuries
  obtain ⟨r126,p127⟩ := one_sub e p126 (by decide) (lhs := 29) (rhs := 30) (dst := 29)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs126 rhs126 rfl
  let u127 := regStep load.actualEntry 392 s 29 (yearDays ((shiftedYear a.input n) % 400))
  change At (a := a) load u127 396 at p127
  have lhs127 : HasWord u127 29 (yearDays ((shiftedYear a.input n) % 400)) := word_set (n := 29) (validReg _ (by decide)) _
  have rhs127 : HasWord u127 28 ((dayOfYear (value a.input n 1) (value a.input n 2))) := (c.yearDay).regKeep (by decide)
  obtain ⟨r127,p128⟩ := one_add e p127 (by decide) (lhs := 29) (rhs := 28) (dst := 29)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs127 rhs127 rfl
  let u128 := regStep load.actualEntry 396 u127 29 ((yearDays ((shiftedYear a.input n) % 400) + (dayOfYear (value a.input n 1) (value a.input n 2))))
  change At (a := a) load u128 398 at p128
  have path := r126.append (r127)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u128,?_,⟨?_,h.frame.mem p128.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ⟩
  · unfold elapsedDaysLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p128.pc
  · exact ((h.stack).regKeep (by decide)).regKeep (by decide)
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((c.era).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 29) (validReg _ (by decide)) _
  · exact ((c.clock).regKeep (by decide)).regKeep (by decide)

theorem elapsedDaysScope (e : Loaded load a) :
    Scoped .linuxRV a.b (elapsedDaysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 392) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
