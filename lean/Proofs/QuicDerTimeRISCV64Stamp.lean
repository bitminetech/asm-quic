import Proofs.QuicDerTimeRISCV64Elapsed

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

structure FullCount (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  cycle : HasWord s 30 ((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)))
  clock : HasWord s 21 (clockWord a.input n)

def fullCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 398,4,[]⟩,
   ⟨b.entry + 402,4,[]⟩,
   ⟨b.entry + 406,4,[]⟩,
   ⟨b.entry + 410,2,[]⟩]

theorem fullCount (e : Loaded load a) (c : WithElapsed a s n 398) :
    ∃ t, Runs a (fullCountLog a.b) s t ∧ FullCount a t n 412 := by
  have h := c.live
  have p128 : At (a := a) load s 398 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r128,p129⟩ := lui128 e p128
  let u129 := regStep load.actualEntry 398 s 5 (147456)
  change At (a := a) load u129 402 at p129
  have lhs129 : HasWord u129 5 (147456) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r129,p130⟩ := one_addi e p129 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs129 (-1359) rfl
  let u130 := regStep load.actualEntry 402 u129 5 (146097)
  change At (a := a) load u130 406 at p130
  have lhs130 : HasWord u130 6 (((shiftedYear a.input n) / 400)) := ((c.era).regKeep (by decide)).regKeep (by decide)
  have rhs130 : HasWord u130 5 (146097) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r130,p131⟩ := one_mul e p130 (by decide) (lhs := 6) (rhs := 5) (dst := 30)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs130 rhs130 rfl
  let u131 := regStep load.actualEntry 406 u130 30 (((shiftedYear a.input n) / 400) * 146097)
  change At (a := a) load u131 410 at p131
  have lhs131 : HasWord u131 30 (((shiftedYear a.input n) / 400) * 146097) := word_set (n := 30) (validReg _ (by decide)) _
  have rhs131 : HasWord u131 29 ((yearDays ((shiftedYear a.input n) % 400) + (dayOfYear (value a.input n 1) (value a.input n 2)))) := (((c.elapsed).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r131,p132⟩ := one_add e p131 (by decide) (lhs := 30) (rhs := 29) (dst := 30)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs131 rhs131 rfl
  let u132 := regStep load.actualEntry 410 u131 30 ((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)))
  change At (a := a) load u132 412 at p132
  have path := r128.append (r129.append (r130.append (r131)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u132,?_,⟨?_,h.frame.mem p132.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ⟩
  · unfold fullCountLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p132.pc
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 30) (validReg _ (by decide)) _
  · exact ((((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

theorem fullCountScope (e : Loaded load a) :
    Scoped .linuxRV a.b (fullCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 398) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 402) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 406) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 410) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure SinceEpoch (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  diff : HasWord s 30 (((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468))
  clock : HasWord s 21 (clockWord a.input n)

def offsetEpochLog (b : Buffers) : List Event :=
  [⟨b.entry + 412,4,[]⟩,
   ⟨b.entry + 416,4,[]⟩,
   ⟨b.entry + 420,4,[]⟩]

theorem offsetEpoch (e : Loaded load a) (c : FullCount a s n 412) :
    ∃ t, Runs a (offsetEpochLog a.b) s t ∧ SinceEpoch a t n 424 := by
  have h := c.live
  have p132 : At (a := a) load s 412 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r132,p133⟩ := lui132 e p132
  let u133 := regStep load.actualEntry 412 s 5 (720896)
  change At (a := a) load u133 416 at p133
  have lhs133 : HasWord u133 5 (720896) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r133,p134⟩ := one_addi e p133 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs133 (-1428) rfl
  let u134 := regStep load.actualEntry 416 u133 5 (719468)
  change At (a := a) load u134 420 at p134
  have lhs134 : HasWord u134 30 ((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2))) := ((c.cycle).regKeep (by decide)).regKeep (by decide)
  have rhs134 : HasWord u134 5 (719468) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r134,p135⟩ := one_sub e p134 (by decide) (lhs := 30) (rhs := 5) (dst := 30)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs134 rhs134 rfl
  let u135 := regStep load.actualEntry 420 u134 30 (((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468))
  change At (a := a) load u135 424 at p135
  have path := r132.append (r133.append (r134))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u135,?_,⟨?_,h.frame.mem p135.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ⟩
  · unfold offsetEpochLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p135.pc
  · exact (((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 30) (validReg _ (by decide)) _
  · exact (((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

theorem offsetEpochScope (e : Loaded load a) :
    Scoped .linuxRV a.b (offsetEpochLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Stamped (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  result : HasWord s 10 ((unixWord a.input n))

def addTimeLog (b : Buffers) : List Event :=
  [⟨b.entry + 424,4,[]⟩,
   ⟨b.entry + 426,4,[]⟩,
   ⟨b.entry + 430,4,[]⟩,
   ⟨b.entry + 434,2,[]⟩]

theorem addTime (e : Loaded load a) (c : SinceEpoch a s n 424) :
    ∃ t, Runs a (addTimeLog a.b) s t ∧ Stamped a t n 436 := by
  have h := c.live
  have p135 : At (a := a) load s 424 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r135,p136⟩ := lui135 e p135
  let u136 := regStep load.actualEntry 424 s 5 (86016)
  change At (a := a) load u136 426 at p136
  have lhs136 : HasWord u136 5 (86016) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r136,p137⟩ := one_addi e p136 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs136 (384) rfl
  let u137 := regStep load.actualEntry 426 u136 5 (86400)
  change At (a := a) load u137 430 at p137
  have lhs137 : HasWord u137 30 (((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468)) := ((c.diff).regKeep (by decide)).regKeep (by decide)
  have rhs137 : HasWord u137 5 (86400) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r137,p138⟩ := one_mul e p137 (by decide) (lhs := 30) (rhs := 5) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs137 rhs137 rfl
  let u138 := regStep load.actualEntry 430 u137 10 (((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468) * 86400)
  change At (a := a) load u138 434 at p138
  have lhs138 : HasWord u138 10 (((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468) * 86400) := word_set (n := 10) (validReg _ (by decide)) _
  have rhs138 : HasWord u138 21 (clockWord a.input n) := (((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r138,p139⟩ := one_add e p138 (by decide) (lhs := 10) (rhs := 21) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs138 rhs138 rfl
  let u139 := regStep load.actualEntry 434 u138 10 ((unixWord a.input n))
  change At (a := a) load u139 436 at p139
  have path := r135.append (r136.append (r137.append (r138)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u139,?_,⟨?_,h.frame.mem p139.frame rfl,?_,h.bank,?_⟩,?_ ⟩
  · unfold addTimeLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p139.pc
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 10) (validReg _ (by decide)) _

theorem addTimeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (addTimeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 426) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 430) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 434) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
