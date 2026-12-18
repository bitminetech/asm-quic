import Proofs.QuicOnStreamFrameScope
import Proofs.QuicOnStreamFrameRISCV64Reject

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 144) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq]
  exact e.geometry.frameWord bound pos

theorem limitCellScope (e : Loaded load a) :
    inside (a.b.scratch .linuxRV) (a.b.limitArgs .linuxRV) 16 := by
  have pos : a.b.limitArgs .linuxRV = frameBase a.b + BitVec.ofNat 64 112 := by
    rw [limitPos,argPos]
    rfl
  rw [pos]
  exact localCell e _ _ (by decide) (by decide)

theorem carryLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (carryLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem highLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (highLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clipLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) (moved : Bool) :
    Scoped .linuxRV a.b (clipLog a.b (location a.input 312) moved) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  cases moved
  · unfold clipLog
    refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 312 (by decide) (by decide)).scope)))) ?_
    refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 134) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

  · unfold clipLog
    refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 312 (by decide) (by decide)).scope)))) ?_
    refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 134) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

theorem decisionLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (decisionLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem jumpLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (jumpLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem resetLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (resetLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 74) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (issueLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 62) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem packLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (packLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 138) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 142) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 32) (w := 8) e.geometry.event (by change 32 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 112 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 150) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 120 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 128 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 136 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem wireLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (wireLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 8 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 40 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 56 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 72 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 88 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 96 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem rejectLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (rejectLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.answerWords.2.1))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 182) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 194) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 198) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 80 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 88 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (Geometry.inStack (localCell e 96 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem segmentCallLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (segmentCallLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 158) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 162) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (stageLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 40) (w := 8) e.geometry.event (by change 40 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 94) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((limitLocals e.geometry).1.cell.write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((limitLocals e.geometry).2.1.cell.write))))) ?_
  exact Scoped.empty

theorem sumLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (sumLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 16) (w := 8) e.geometry.event (by change 16 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset (d := 24) (w := 8) e.geometry.event (by change 24 + 8 ≤ 48; decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (checkLog a.b) := by
  have len : (a.b.code .linuxRV).size = 212 := rfl
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rangeScope (e : Loaded load a) : Scoped .linuxRV a.b (rangeLog a) := by
  unfold rangeLog
  apply (carryLogScope e).append
  split
  · exact highLogScope e
  · exact Scoped.empty

theorem prepareScope (e : Loaded load a) : Scoped .linuxRV a.b (prepareLog a.b) :=
  (stageLogScope e).append (wireLogScope e)

theorem finishScope (e : Loaded load a) : Scoped .linuxRV a.b (finishLog a.b) :=
  (resetLogScope e).append (exitLogScope e)

end Quic.OnStreamFrame.RISCV64
