import Proofs.QuicDerTimeRISCV64Stamp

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

def markLog (b : Buffers) : List Event :=
  [⟨b.entry + 436,4,[]⟩,
   ⟨b.entry + 438,2,[]⟩]

theorem mark (e : Loaded load a) (c : Stamped a s n 436) :
    ∃ t, Runs a (markLog a.b) s t ∧ Answer a t ⟨1,unixWord a.input n⟩ := by
  have h := c.live
  have p139 : At (a := a) load s 436 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r139,p140⟩ := one_addi e p139 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (1) rfl
  let u140 := regStep load.actualEntry 436 s 5 (1)
  change At (a := a) load u140 438 at p140
  obtain ⟨b,f⟩ := one_jal e p140 (dest := 444) (by decide) 6 rfl (pc_relative _ _ rfl) (by decide)
  have path := r139.append (b)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨jumpStep load.actualEntry 438 u140 (address load.actualEntry 444),?_,⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ⟩
  · unfold markLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact f.pc
  · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (word_set (n := 5) (validReg _ (by decide)) _) (by decide) (by decide)
  · exact jump_keeps ((c.result).regKeep (by decide)) (by decide) (by decide)

theorem markScope (e : Loaded load a) :
    Scoped .linuxRV a.b (markLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 436) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 438) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def successLog (b : Buffers) (x : Input) (n : Nat) :=
  sumLog b ++
  (shiftLog b x n ++
  (toEraLog b ++
  (moveMonthLog b ++
  (monthOffsetLog b ++
  (addDayLog b ++
  (partialCountLog b ++
  (centuryCountLog b ++
  (elapsedDaysLog b ++
  (fullCountLog b ++
  (offsetEpochLog b ++
  (addTimeLog b ++
  (markLog b))))))))))))

theorem successScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (successLog a.b a.input n) :=
  (sumScope e).append (
    (shiftScope e n).append (
    (toEraScope e).append (
    (moveMonthScope e).append (
    (monthOffsetScope e).append (
    (addDayScope e).append (
    (partialCountScope e).append (
    (centuryCountScope e).append (
    (elapsedDaysScope e).append (
    (fullCountScope e).append (
    (offsetEpochScope e).append (
    (addTimeScope e).append (
    markScope e))))))))))))

theorem successBound (b : Buffers) (x : Input) (n : Nat) :
    cost ((successLog b x n).map Observation.step) ≤ 46 := by
  have sh := shiftBound b x n
  rw [cost_steps]
  simp only [successLog,List.length_append]
  change 7 + ((shiftLog b x n).length + _ ) ≤ 46
  have bound : (shiftLog b x n).length + 35 ≤ 39 := by omega
  exact (show 7 + ((shiftLog b x n).length + 35) ≤ 46 by omega)

theorem success (e : Loaded load a) (sh : Shape a.input n) (ok : ¬ invalid a.input n)
    (c : ClockRegs a s n 294) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      ((successLog a.b a.input n).map Observation.step) s t ∧ Answer a t (reference a.input) := by
  obtain ⟨s0,r0,c0⟩ := sumTime e c
  obtain ⟨s1,r1,c1⟩ := shiftYear e c0
  obtain ⟨s2,r2,c2⟩ := toEra e c1
  obtain ⟨s3,r3,c3⟩ := moveMonth e c2
  obtain ⟨s4,r4,c4⟩ := monthOffset e c3
  obtain ⟨s5,r5,c5⟩ := addDay e c4
  obtain ⟨s6,r6,c6⟩ := partialCount e c5
  obtain ⟨s7,r7,c7⟩ := centuryCount e c6
  obtain ⟨s8,r8,c8⟩ := elapsedDays e c7
  obtain ⟨s9,r9,c9⟩ := fullCount e c8
  obtain ⟨s10,r10,c10⟩ := offsetEpoch e c9
  obtain ⟨s11,r11,c11⟩ := addTime e c10
  obtain ⟨s12,r12,c12⟩ := mark e c11
  rw [verdict sh,if_neg ok,←stampWord sh ok]
  exact ⟨_,.block (r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12))))))))))))) (successScope e n),c12⟩

end Quic.DerTime.RISCV64
