import Proofs.QuicRecordSentX86Epilogue

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem chargeLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (chargeLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 8) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.connField e.geometry (d := 2224) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 40) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 8) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.connField e.geometry (d := 2224) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem connectLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (connectLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 13) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl e.geometry.zeroWord.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 23) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 8) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copySetupLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (copySetupLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have cell144 : inside (a.b.scratch os.profile) (frameBase a.b + 16) 8 := by
    have eq : frameBase a.b + 16 = a.b.fp os.profile + BitVec.ofNat 64 16 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 16) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell144))) ?_
  refine Scoped.cons (e.geometry.observed (d := 149) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyCallLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (copyCallLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell154 : inside (a.b.scratch os.profile) (frameBase a.b - 8) 8 := by
    cases os <;> exact e.geometry.nested
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell154))) ?_
  exact Scoped.empty

theorem spaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (spaceLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell206 : inside (a.b.scratch os.profile) (frameBase a.b - 8) 8 := by
    cases os <;> exact e.geometry.nested
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell206))) ?_
  exact Scoped.empty

theorem spaceSetupLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (spaceSetupLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 197) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 201) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (timerLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell258 : inside (a.b.scratch os.profile) (frameBase a.b - 8) 8 := by
    cases os <;> exact e.geometry.nested
  refine Scoped.cons (e.geometry.observed (d := 258) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell258))) ?_
  exact Scoped.empty

theorem timerSetupLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (timerSetupLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 251) (w := 7) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flightLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (flightLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 159) (w := 7) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem elicitLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (elicitLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 7) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 195) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem incSpaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (incSpaceLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 219) (w := 7) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.spaceField e.geometry (d := 488) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 226) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 230) (w := 7) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.spaceField e.geometry (d := 488) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem loadSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (loadSlotLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell44 : inside (a.b.scratch os.profile) (frameBase a.b + 8) 8 := by
    have eq : frameBase a.b + 8 = a.b.fp os.profile + BitVec.ofNat 64 8 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 8) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack cell44))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 49) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem numberSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (numberSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 8) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 3) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.firstField e.geometry).hit))) ?_
  exact Scoped.empty

theorem packSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (packSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 24) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 94) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 32) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 101) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 105) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 16) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 40) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.slotField e.geometry (d := 16) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem pushLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell0 : inside (a.b.scratch os.profile) (a.b.sp - 8) 8 := by
    have eq : a.b.sp - 8 = a.b.fp os.profile + BitVec.ofNat 64 64 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact e.geometry.frameWord (off := 64) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr cell0))) ?_
  have cell1 : inside (a.b.scratch os.profile) (a.b.sp - 16) 8 := by
    have eq : a.b.sp - 16 = a.b.fp os.profile + BitVec.ofNat 64 56 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact e.geometry.frameWord (off := 56) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr cell1))) ?_
  have cell2 : inside (a.b.scratch os.profile) (a.b.sp - 24) 8 := by
    have eq : a.b.sp - 24 = a.b.fp os.profile + BitVec.ofNat 64 48 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact e.geometry.frameWord (off := 48) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell2))) ?_
  have cell4 : inside (a.b.scratch os.profile) (a.b.sp - 32) 8 := by
    have eq : a.b.sp - 32 = a.b.fp os.profile + BitVec.ofNat 64 40 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact e.geometry.frameWord (off := 40) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell4))) ?_
  exact Scoped.empty

theorem recordLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (recordLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell39 : inside (a.b.scratch os.profile) (frameBase a.b - 8) 8 := by
    cases os <;> exact e.geometry.nested
  refine Scoped.cons (e.geometry.observed (d := 39) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell39))) ?_
  exact Scoped.empty

theorem reserveSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (reserveSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 8) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.connField e.geometry (d := 2216) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 8) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.connField e.geometry (d := 2216) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem selectSpaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (selectSpaceLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  have cell211 : inside (a.b.scratch os.profile) (frameBase a.b + 8) 8 := by
    have eq : frameBase a.b + 8 = a.b.fp os.profile + BitVec.ofNat 64 8 := by
      rw [frame_eq a.b os]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 8) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 211) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack cell211))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stampSlotLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (stampSlotLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 79) (w := 7) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.clockField e.geometry).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.slotField e.geometry (d := 8) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem timeSpaceLog_scope (e : Loaded load a) :
    Scoped os.profile a.b (timeSpaceLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 237) (w := 7) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.clockField e.geometry).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.spaceField e.geometry (d := 64) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

end Quic.RecordSent.X86_64
