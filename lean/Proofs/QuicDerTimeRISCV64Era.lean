import Proofs.QuicDerTimeRISCV64Shift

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

structure InEra (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  remYr : HasWord s 7 (((shiftedYear a.input n) % 400))
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  clock : HasWord s 21 (clockWord a.input n)

def toEraLog (b : Buffers) : List Event :=
  [⟨b.entry + 324,4,[]⟩,
   ⟨b.entry + 328,4,[]⟩,
   ⟨b.entry + 332,4,[]⟩,
   ⟨b.entry + 336,4,[]⟩]

theorem toEra (e : Loaded load a) (c : Shifted a s n 324) :
    ∃ t, Runs a (toEraLog a.b) s t ∧ InEra a t n 340 := by
  have h := c.live
  have p106 : At (a := a) load s 324 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r106,p107⟩ := one_addi e p106 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (400) rfl
  let u107 := regStep load.actualEntry 324 s 5 (400)
  change At (a := a) load u107 328 at p107
  have lhs107 : HasWord u107 18 (shiftedYear a.input n) := (c.shifted).regKeep (by decide)
  have rhs107 : HasWord u107 5 (400) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r107,p108⟩ := one_div e p107 (by decide) (lhs := 18) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs107 rhs107 (by decide) rfl
  let u108 := regStep load.actualEntry 328 u107 6 (((shiftedYear a.input n) / 400))
  change At (a := a) load u108 332 at p108
  have lhs108 : HasWord u108 6 (((shiftedYear a.input n) / 400)) := word_set (n := 6) (validReg _ (by decide)) _
  have rhs108 : HasWord u108 5 (400) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r108,p109⟩ := one_mul e p108 (by decide) (lhs := 6) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs108 rhs108 rfl
  let u109 := regStep load.actualEntry 332 u108 7 (((shiftedYear a.input n) / 400) * 400)
  change At (a := a) load u109 336 at p109
  have lhs109 : HasWord u109 18 (shiftedYear a.input n) := (((c.shifted).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have rhs109 : HasWord u109 7 (((shiftedYear a.input n) / 400) * 400) := word_set (n := 7) (validReg _ (by decide)) _
  obtain ⟨r109,p110⟩ := one_sub e p109 (by decide) (lhs := 18) (rhs := 7) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs109 rhs109 rfl
  rw [remainder] at r109 p110
  let u110 := regStep load.actualEntry 336 u109 7 (((shiftedYear a.input n) % 400))
  change At (a := a) load u110 340 at p110
  have path := r106.append (r107.append (r108.append (r109)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u110,?_,⟨?_,h.frame.mem p110.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold toEraLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p110.pc
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 7) (validReg _ (by decide)) _
  · exact ((((c.month).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

theorem toEraScope (e : Loaded load a) :
    Scoped .linuxRV a.b (toEraLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure InMarch (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  era : HasWord s 6 (((shiftedYear a.input n) / 400))
  remYr : HasWord s 7 (((shiftedYear a.input n) % 400))
  marchMonth : HasWord s 28 ((((value a.input n 1) + 9) % 12))
  day : HasWord s 20 ((value a.input n 2))
  clock : HasWord s 21 (clockWord a.input n)

def moveMonthLog (b : Buffers) : List Event :=
  [⟨b.entry + 340,4,[]⟩,
   ⟨b.entry + 344,4,[]⟩,
   ⟨b.entry + 346,4,[]⟩]

theorem moveMonth (e : Loaded load a) (c : InEra a s n 340) :
    ∃ t, Runs a (moveMonthLog a.b) s t ∧ InMarch a t n 350 := by
  have h := c.live
  have p110 : At (a := a) load s 340 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs110 : HasWord s 19 ((value a.input n 1)) := c.month
  obtain ⟨r110,p111⟩ := one_addi e p110 (by decide) (src := 19) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs110 (9) rfl
  let u111 := regStep load.actualEntry 340 s 28 ((value a.input n 1) + 9)
  change At (a := a) load u111 344 at p111
  obtain ⟨r111,p112⟩ := one_addi e p111 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (12) rfl
  let u112 := regStep load.actualEntry 344 u111 5 (12)
  change At (a := a) load u112 346 at p112
  have lhs112 : HasWord u112 28 ((value a.input n 1) + 9) := (word_set (n := 28) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs112 : HasWord u112 5 (12) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r112,p113⟩ := one_rem e p112 (by decide) (lhs := 28) (rhs := 5) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs112 rhs112 (by decide) rfl
  let u113 := regStep load.actualEntry 346 u112 28 ((((value a.input n 1) + 9) % 12))
  change At (a := a) load u113 350 at p113
  have path := r110.append (r111.append (r112))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u113,?_,⟨?_,h.frame.mem p113.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold moveMonthLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p113.pc
  · exact (((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.era).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.remYr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 28) (validReg _ (by decide)) _
  · exact (((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.clock).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

theorem moveMonthScope (e : Loaded load a) :
    Scoped .linuxRV a.b (moveMonthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 346) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
