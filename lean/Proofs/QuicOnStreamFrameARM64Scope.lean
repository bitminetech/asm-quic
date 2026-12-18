import Proofs.QuicOnStreamFrameScope
import Proofs.QuicOnStreamFrameARM64Reject

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 128) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem limitCellScope (e : Loaded load a) :
    inside (a.b.scratch os.profile) (a.b.limitArgs os.profile) 16 := by
  have pos : a.b.limitArgs os.profile = frameBase a.b + BitVec.ofNat 64 96 := by
    rw [limitPos,argPos]
    cases os <;> rfl
  rw [pos]
  exact localCell e _ _ (by decide) (by decide)

theorem carryLogScope (e : Loaded load a) :
    Scoped os.profile a.b (carryLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem highLogScope (e : Loaded load a) :
    Scoped os.profile a.b (highLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clipLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) (moved : Bool) :
    Scoped os.profile a.b (clipLog a.b (location a.input 312) moved) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 312 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem decisionLogScope (e : Loaded load a) :
    Scoped os.profile a.b (decisionLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem jumpLogScope (e : Loaded load a) :
    Scoped os.profile a.b (jumpLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resetLogScope (e : Loaded load a) :
    Scoped os.profile a.b (resetLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem packLogScope (e : Loaded load a) :
    Scoped os.profile a.b (packLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 32) (w := 8) e.geometry.event (by change 32 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 96 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 112 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem wireLogScope (e : Loaded load a) :
    Scoped os.profile a.b (wireLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem rejectLogScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 80 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 64 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem segmentCallLogScope (e : Loaded load a) :
    Scoped os.profile a.b (segmentCallLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageLogScope (e : Loaded load a) :
    Scoped os.profile a.b (stageLog os a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 40) (w := 8) e.geometry.event (by change 40 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (limitCellScope e))))) ?_
  exact Scoped.empty

theorem sumLogScope (e : Loaded load a) :
    Scoped os.profile a.b (sumLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 16) e.geometry.event (by change 16 + 16 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped os.profile a.b (checkLog a.b) := by
  have len : (a.b.code os.profile).size = 240 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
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

end Quic.OnStreamFrame.ARM64
