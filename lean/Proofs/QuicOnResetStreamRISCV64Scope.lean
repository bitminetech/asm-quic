import Proofs.QuicOnResetStreamRISCV64Back
import Proofs.QuicOnResetStreamScope


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 112) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq]
  exact e.geometry.frameWord bound pos

theorem pushLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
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

theorem issueLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (issueLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (checkLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 38) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem prepareLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (prepareLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.requestWords.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem decisionLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (decisionLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem peerCodeLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (peerCodeLog a.b (location a.input 56)) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.maximum.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 94) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 56 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem chargeLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (chargeLog a.b (location a.input 312) (totalAddress a.input)) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.sizeCell.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (deliveredCell a.input e.geometry nz).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (totalCell a.input e.geometry nz).hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (totalCell a.input e.geometry nz).hit)))) ?_
  exact Scoped.empty

theorem sizeStoreLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (sizeStoreLog a.b (location a.input 312)) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (deliveredCell a.input e.geometry nz).hit)))) ?_
  exact Scoped.empty

theorem signalLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (signalLog a.b (location a.input 48)) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem dropLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (dropLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 150) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 190 := rfl
  refine Scoped.cons (e.geometry.observed (d := 158) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 162) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 80 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 88 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 182) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 96 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem setScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (setLog a.b (pointer a.input) (connection a.input)) := by
  exact ((((peerCodeLogScope e nz)).append (chargeLogScope e nz)).append
    (sizeStoreLogScope e nz)).append (signalLogScope e nz)

end Quic.OnResetStream.RISCV64
