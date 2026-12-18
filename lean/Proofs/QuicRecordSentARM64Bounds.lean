import Proofs.QuicRecordSentARM64Epilogue

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem chargeLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (chargeLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.connField e.geometry (d := 2224) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 40) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.connField e.geometry (d := 2224) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem connectLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (connectLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl e.geometry.zeroWord.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copySetupLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (copySetupLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have cell136 : inside (a.b.scratch os.profile) (frameBase a.b + 72) 8 := by
    have eq : frameBase a.b + 72 = a.b.fp os.profile + BitVec.ofNat 64 72 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 72) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell136))) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyCallLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (copyCallLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (spaceLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceSetupLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (spaceSetupLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (timerLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerSetupLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (timerSetupLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flightLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (flightLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem elicitLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (elicitLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem incSpaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (incSpaceLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.spaceField e.geometry (d := 488) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.spaceField e.geometry (d := 488) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem loadSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (loadSlotLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  have cell52 : inside (a.b.scratch os.profile) (frameBase a.b + 64) 8 := by
    have eq : frameBase a.b + 64 = a.b.fp os.profile + BitVec.ofNat 64 64 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 64) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack cell52))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem numberSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (numberSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 8) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.firstField e.geometry).hit))) ?_
  exact Scoped.empty

theorem packSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (packSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 24) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 32) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 16) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 40) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.slotField e.geometry (d := 16) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem pushLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  have cell0 : inside (a.b.scratch os.profile) (frameBase a.b + 0) 16 := by
    have eq : frameBase a.b + 0 = a.b.fp os.profile + BitVec.ofNat 64 0 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 0) (w := 16) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell0))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have cell8 : inside (a.b.scratch os.profile) (frameBase a.b + 16) 16 := by
    have eq : frameBase a.b + 16 = a.b.fp os.profile + BitVec.ofNat 64 16 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 16) (w := 16) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell8))) ?_
  have cell12 : inside (a.b.scratch os.profile) (frameBase a.b + 32) 16 := by
    have eq : frameBase a.b + 32 = a.b.fp os.profile + BitVec.ofNat 64 32 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 32) (w := 16) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell12))) ?_
  have cell16 : inside (a.b.scratch os.profile) (frameBase a.b + 48) 16 := by
    have eq : frameBase a.b + 48 = a.b.fp os.profile + BitVec.ofNat 64 48 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 48) (w := 16) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell16))) ?_
  exact Scoped.empty

theorem recordLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (recordLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem reserveSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (reserveSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.connField e.geometry (d := 2216) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.connField e.geometry (d := 2216) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem selectSpaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (selectSpaceLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  have cell192 : inside (a.b.scratch os.profile) (frameBase a.b + 64) 8 := by
    have eq : frameBase a.b + 64 = a.b.fp os.profile + BitVec.ofNat 64 64 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 64) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack cell192))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stampSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (stampSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.clockField e.geometry).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.slotField e.geometry (d := 8) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem timeSpaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (timeSpaceLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.clockField e.geometry).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.spaceField e.geometry (d := 64) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

end Quic.RecordSent.ARM64
