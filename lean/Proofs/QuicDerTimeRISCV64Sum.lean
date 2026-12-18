import Proofs.QuicDerTimeCivil
import Proofs.QuicDerTimeRISCV64Validation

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

structure WithTime (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  clock : HasWord s 21 (clockWord a.input n)

theorem lui96 (e : Loaded load a) (h : At (a := a) load s 294) :
    Runs a [observe (address load.actualEntry 294) 294 s] s
        (regStep load.actualEntry 294 s 28 4096) ∧
      At (a := a) load (regStep load.actualEntry 294 s 28 4096) 296 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt 294)) =
      .UTYPE (1,r 28,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 28 (validReg _ (by decide)) _]
  rfl

theorem lui128 (e : Loaded load a) (h : At (a := a) load s 398) :
    Runs a [observe (address load.actualEntry 398) 398 s] s
        (regStep load.actualEntry 398 s 5 147456) ∧
      At (a := a) load (regStep load.actualEntry 398 s 5 147456) 402 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt 398)) =
      .UTYPE (36,r 5,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (validReg _ (by decide)) _]
  rfl

theorem lui132 (e : Loaded load a) (h : At (a := a) load s 412) :
    Runs a [observe (address load.actualEntry 412) 412 s] s
        (regStep load.actualEntry 412 s 5 720896) ∧
      At (a := a) load (regStep load.actualEntry 412 s 5 720896) 416 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt 412)) =
      .UTYPE (176,r 5,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (validReg _ (by decide)) _]
  rfl

theorem lui135 (e : Loaded load a) (h : At (a := a) load s 424) :
    Runs a [observe (address load.actualEntry 424) 424 s] s
        (regStep load.actualEntry 424 s 5 86016) ∧
      At (a := a) load (regStep load.actualEntry 424 s 5 86016) 426 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt 424)) =
      .UTYPE (21,r 5,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (validReg _ (by decide)) _]
  rfl

def sumLog (b : Buffers) : List Event :=
  [⟨b.entry + 294,2,[]⟩,
   ⟨b.entry + 296,4,[]⟩,
   ⟨b.entry + 300,4,[]⟩,
   ⟨b.entry + 304,4,[]⟩,
   ⟨b.entry + 308,4,[]⟩,
   ⟨b.entry + 312,4,[]⟩,
   ⟨b.entry + 314,2,[]⟩]

theorem sumTime (e : Loaded load a) (c : ClockRegs a s n 294) :
    ∃ t, Runs a (sumLog a.b) s t ∧ WithTime a t n 316 := by
  have h := c.fields.live
  have p96 : At (a := a) load s 294 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r96,p97⟩ := lui96 e p96
  let u97 := regStep load.actualEntry 294 s 28 (4096)
  change At (a := a) load u97 296 at p97
  have lhs97 : HasWord u97 28 (4096) := word_set (n := 28) (validReg _ (by decide)) _
  obtain ⟨r97,p98⟩ := one_addi e p97 (by decide) (src := 28) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs97 (-496) rfl
  let u98 := regStep load.actualEntry 296 u97 28 (3600)
  change At (a := a) load u98 300 at p98
  have lhs98 : HasWord u98 5 ((value a.input n 3)) := ((c.hour).regKeep (by decide)).regKeep (by decide)
  have rhs98 : HasWord u98 28 (3600) := word_set (n := 28) (validReg _ (by decide)) _
  obtain ⟨r98,p99⟩ := one_mul e p98 (by decide) (lhs := 5) (rhs := 28) (dst := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs98 rhs98 rfl
  let u99 := regStep load.actualEntry 300 u98 21 ((value a.input n 3) * 3600)
  change At (a := a) load u99 304 at p99
  obtain ⟨r99,p100⟩ := one_addi e p99 (by decide) (src := 0) (dst := 28)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (60) rfl
  let u100 := regStep load.actualEntry 304 u99 28 (60)
  change At (a := a) load u100 308 at p100
  have lhs100 : HasWord u100 6 ((value a.input n 4)) := ((((c.minute).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have rhs100 : HasWord u100 28 (60) := word_set (n := 28) (validReg _ (by decide)) _
  obtain ⟨r100,p101⟩ := one_mul e p100 (by decide) (lhs := 6) (rhs := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs100 rhs100 rfl
  let u101 := regStep load.actualEntry 308 u100 6 ((value a.input n 4) * 60)
  change At (a := a) load u101 312 at p101
  have lhs101 : HasWord u101 21 ((value a.input n 3) * 3600) := ((word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  have rhs101 : HasWord u101 6 ((value a.input n 4) * 60) := word_set (n := 6) (validReg _ (by decide)) _
  obtain ⟨r101,p102⟩ := one_add e p101 (by decide) (lhs := 21) (rhs := 6) (dst := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs101 rhs101 rfl
  let u102 := regStep load.actualEntry 312 u101 21 ((value a.input n 3) * 3600 + (value a.input n 4) * 60)
  change At (a := a) load u102 314 at p102
  have lhs102 : HasWord u102 21 ((value a.input n 3) * 3600 + (value a.input n 4) * 60) := word_set (n := 21) (validReg _ (by decide)) _
  have rhs102 : HasWord u102 7 ((value a.input n 5)) := ((((((c.second).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r102,p103⟩ := one_add e p102 (by decide) (lhs := 21) (rhs := 7) (dst := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs102 rhs102 rfl
  let u103 := regStep load.actualEntry 314 u102 21 (clockWord a.input n)
  change At (a := a) load u103 316 at p103
  have path := r96.append (r97.append (r98.append (r99.append (r100.append (r101.append (r102))))))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u103,?_,⟨?_,h.frame.mem p103.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ⟩
  · unfold sumLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p103.pc
  · exact (((((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((((c.year).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((((c.month).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 21) (validReg _ (by decide)) _

theorem sumScope (e : Loaded load a) :
    Scoped .linuxRV a.b (sumLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 294) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 314) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.DerTime.RISCV64
