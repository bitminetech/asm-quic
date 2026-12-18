import Proofs.QuicRecordSentRISCV64Epilogue

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem chargeLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (chargeLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.connField e.geometry (d := 2224) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 40) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.connField e.geometry (d := 2224) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem connectLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (connectLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl e.geometry.zeroWord.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 50) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copySetupLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (copySetupLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have cell144 : inside (a.b.scratch .linuxRV) (frameBase a.b + 120) 8 := by
    have eq : frameBase a.b + 120 = a.b.fp .linuxRV + BitVec.ofNat 64 120 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 120) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell144))) ?_
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyCallLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (copyCallLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (spaceLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceSetupLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (spaceSetupLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 194) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (timerLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 230) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem timerSetupLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (timerSetupLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 226) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flightLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (flightLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem elicitLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (elicitLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 182) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem incSpaceLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (incSpaceLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.spaceField e.geometry (d := 488) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.spaceField e.geometry (d := 488) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem loadSlotLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (loadSlotLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  have cell56 : inside (a.b.scratch .linuxRV) (frameBase a.b + 112) 8 := by
    have eq : frameBase a.b + 112 = a.b.fp .linuxRV + BitVec.ofNat 64 112 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 112) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack cell56))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem numberSlotLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (numberSlotLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 8) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.firstField e.geometry).hit))) ?_
  exact Scoped.empty

theorem packSlotLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (packSlotLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 24) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 32) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 16) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.geometry.requestWord (d := 40) (by decide) (by decide)).hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 122) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.slotField e.geometry (d := 16) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem pushLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have cell2 : inside (a.b.scratch .linuxRV) (frameBase a.b + 0) 8 := by
    have eq : frameBase a.b + 0 = a.b.fp .linuxRV + BitVec.ofNat 64 0 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 0) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell2))) ?_
  have cell4 : inside (a.b.scratch .linuxRV) (frameBase a.b + 8) 8 := by
    have eq : frameBase a.b + 8 = a.b.fp .linuxRV + BitVec.ofNat 64 8 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 8) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell4))) ?_
  have cell6 : inside (a.b.scratch .linuxRV) (frameBase a.b + 16) 8 := by
    have eq : frameBase a.b + 16 = a.b.fp .linuxRV + BitVec.ofNat 64 16 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 16) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell6))) ?_
  have cell8 : inside (a.b.scratch .linuxRV) (frameBase a.b + 24) 8 := by
    have eq : frameBase a.b + 24 = a.b.fp .linuxRV + BitVec.ofNat 64 24 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 24) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell8))) ?_
  have cell10 : inside (a.b.scratch .linuxRV) (frameBase a.b + 32) 8 := by
    have eq : frameBase a.b + 32 = a.b.fp .linuxRV + BitVec.ofNat 64 32 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 32) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell10))) ?_
  have cell12 : inside (a.b.scratch .linuxRV) (frameBase a.b + 40) 8 := by
    have eq : frameBase a.b + 40 = a.b.fp .linuxRV + BitVec.ofNat 64 40 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 40) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell12))) ?_
  have cell14 : inside (a.b.scratch .linuxRV) (frameBase a.b + 48) 8 := by
    have eq : frameBase a.b + 48 = a.b.fp .linuxRV + BitVec.ofNat 64 48 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 48) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell14))) ?_
  have cell16 : inside (a.b.scratch .linuxRV) (frameBase a.b + 56) 8 := by
    have eq : frameBase a.b + 56 = a.b.fp .linuxRV + BitVec.ofNat 64 56 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 56) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell16))) ?_
  have cell18 : inside (a.b.scratch .linuxRV) (frameBase a.b + 64) 8 := by
    have eq : frameBase a.b + 64 = a.b.fp .linuxRV + BitVec.ofNat 64 64 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 64) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 18) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell18))) ?_
  have cell20 : inside (a.b.scratch .linuxRV) (frameBase a.b + 72) 8 := by
    have eq : frameBase a.b + 72 = a.b.fp .linuxRV + BitVec.ofNat 64 72 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 72) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell20))) ?_
  have cell22 : inside (a.b.scratch .linuxRV) (frameBase a.b + 80) 8 := by
    have eq : frameBase a.b + 80 = a.b.fp .linuxRV + BitVec.ofNat 64 80 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 80) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell22))) ?_
  have cell24 : inside (a.b.scratch .linuxRV) (frameBase a.b + 88) 8 := by
    have eq : frameBase a.b + 88 = a.b.fp .linuxRV + BitVec.ofNat 64 88 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 88) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell24))) ?_
  have cell26 : inside (a.b.scratch .linuxRV) (frameBase a.b + 96) 8 := by
    have eq : frameBase a.b + 96 = a.b.fp .linuxRV + BitVec.ofNat 64 96 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 96) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell26))) ?_
  exact Scoped.empty

theorem recordLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (recordLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem reserveSlotLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (reserveSlotLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 62) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.connField e.geometry (d := 2216) (by decide) (by decide)).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.connField e.geometry (d := 2216) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem selectSpaceLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (selectSpaceLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  have cell200 : inside (a.b.scratch .linuxRV) (frameBase a.b + 112) 8 := by
    have eq : frameBase a.b + 112 = a.b.fp .linuxRV + BitVec.ofNat 64 112 := by
      rw [frame_eq a.b]; rfl
    rw [eq]
    exact e.geometry.frameWord (off := 112) (w := 8) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack cell200))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 202) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stampSlotLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (stampSlotLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.clockField e.geometry).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.slotField e.geometry (d := 8) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

theorem timeSpaceLog_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (timeSpaceLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl (e.input.clockField e.geometry).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl (e.input.spaceField e.geometry (d := 64) (by decide) (by decide)).hit))) ?_
  exact Scoped.empty

end Quic.RecordSent.RISCV64
