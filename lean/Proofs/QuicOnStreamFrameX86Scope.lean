import Proofs.QuicOnStreamFrameScope
import Proofs.QuicOnStreamFrameX86Reject

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 88) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem pushed (e : Loaded load a) (d : Nat) (fit : 8 ≤ d) (hi : d ≤ 88) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (88-d) := by
    unfold frameBase
    have eq : BitVec.ofNat 64 d + BitVec.ofNat 64 (88-d) = 88 := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (show d ≤ 88 by omega)]; rfl
    rw [← eq]; bv_omega
  rw [addr]
  exact localCell e _ _ (by omega) (by decide)

theorem limitCellScope (e : Loaded load a) :
    inside (a.b.scratch os.profile) (a.b.limitArgs os.profile) 16 := by
  have pos : a.b.limitArgs os.profile = frameBase a.b + BitVec.ofNat 64 16 := by
    rw [limitPos,argPos]
    cases os <;> rfl
  rw [pos]
  exact localCell e _ _ (by decide) (by decide)

theorem carryLogScope (e : Loaded load a) :
    Scoped os.profile a.b (carryLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem highLogScope (e : Loaded load a) :
    Scoped os.profile a.b (highLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 45) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 49) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clipLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) (moved : Bool) :
    Scoped os.profile a.b (clipLog a.b (location a.input 312) moved) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 137) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 312 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 8) e.geometry.event (by change 16 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 149) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 159) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem decisionLogScope (e : Loaded load a) :
    Scoped os.profile a.b (decisionLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 131) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 135) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem jumpLogScope (e : Loaded load a) :
    Scoped os.profile a.b (jumpLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resetLogScope (e : Loaded load a) :
    Scoped os.profile a.b (resetLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 221) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 79) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 87) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 55) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (nested_cell e).1.write)))) ?_
  exact Scoped.empty

theorem packLogScope (e : Loaded load a) :
    Scoped os.profile a.b (packLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 161) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 8 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 169) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 32) (w := 8) e.geometry.event (by change 32 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 179) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 183) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (by simpa only [BitVec.add_zero] using localCell e 0 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem wireLogScope (e : Loaded load a) :
    Scoped os.profile a.b (wireLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 111) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 115) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 123) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (nested_cell e).1.write)))) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 24 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 32 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 40 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 48 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem rejectLogScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 213) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 223) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 227) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (pushed e 48 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 229) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (pushed e 40 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 231) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (pushed e 32 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 233) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (pushed e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 235) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (pushed e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (pushed e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 237) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (return_slot e)))))) ?_
  exact Scoped.empty

theorem segmentCallLogScope (e : Loaded load a) :
    Scoped os.profile a.b (segmentCallLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 187) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 193) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 199) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (nested_cell e).1.write)))) ?_
  exact Scoped.empty

theorem stageLogScope (e : Loaded load a) :
    Scoped os.profile a.b (stageLog os a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 93) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 40) (w := 8) e.geometry.event (by change 40 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((limitLocals e.geometry).1.cell.write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 103) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((limitLocals e.geometry).2.1.cell.write))))) ?_
  exact Scoped.empty

theorem sumLogScope (e : Loaded load a) :
    Scoped os.profile a.b (sumLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 17) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 23) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 8) e.geometry.event (by change 16 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 31) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 24) (w := 8) e.geometry.event (by change 24 + 8 ≤ 48; decide) (by decide))))) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped os.profile a.b (checkLog a.b) := by
  have len : (a.b.code os.profile).size = 238 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 63) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 67) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rangeScope (e : Loaded load a) : Scoped os.profile a.b (rangeLog a) := by
  unfold rangeLog
  apply (carryLogScope e).append
  split
  · exact highLogScope e
  · exact Scoped.empty

theorem prepareScope (e : Loaded load a) : Scoped os.profile a.b (prepareLog os a.b) :=
  (stageLogScope e).append (wireLogScope e)

theorem finishScope (e : Loaded load a) : Scoped os.profile a.b (finishLog a.b) :=
  (resetLogScope e).append (exitLogScope e)

end Quic.OnStreamFrame.X86_64
