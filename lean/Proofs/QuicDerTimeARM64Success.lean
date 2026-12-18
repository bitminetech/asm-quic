import Proofs.QuicDerTimeARM64Stamp

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

def markLog (b : Buffers) : List Event :=
  [⟨b.entry + 528,4,[]⟩,
   ⟨b.entry + 532,4,[]⟩]

theorem mark (e : Loaded load a) (c : Stamped a s n 528) :
    ∃ t, Runs a (markLog a.b) s t ∧ Answer a t ⟨1,unixWord a.input n⟩ := by
  have h := c.live
  have p := h.atPC
  let u133 := opd2800029 s
  have r132 := site132 e p
  have p133 : At a u133 532 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have b := site133 e p133
  have path := r132.append b
  refine ⟨_,path,⟨⟨?_,p133.live,p133.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,rfl,c.result⟩
  change u133.pc+12 = _
  rw [p133.pc,BitVec.add_assoc];rfl

theorem markScope (e : Loaded load a) :
    Scoped os.profile a.b (markLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 528) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 532) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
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
    Scoped os.profile a.b (successLog a.b a.input n) :=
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
  change 4 + ((shiftLog b x n).length + _ ) ≤ 46
  have bound : (shiftLog b x n).length + 39 ≤ 42 := by omega
  exact (show 4 + ((shiftLog b x n).length + 39) ≤ 46 by omega)

theorem success (e : Loaded load a) (sh : Shape a.input n) (ok : ¬ invalid a.input n)
    (c : ClockRegs a s n 352) :
    ∃ t, Route engine os.profile a.b (children os a.callee)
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

end Quic.DerTime.ARM64
