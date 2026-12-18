import Proofs.QuicOnStopSendingRISCV64Back
import Proofs.QuicOnStopSendingScope


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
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
  have len : (a.b.code .linuxRV).size = 132 := rfl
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
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (issueLog a.b) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.maximum.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (checkLog a.b) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 38) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem guardLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (guardLog a.b (location a.input 48)) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 50) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem put56LogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (put56Log a.b (location a.input 56)) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 56 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem put64LogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (put64Log a.b (location a.input 64)) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 64 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem put48LogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (put48Log a.b (location a.input 48)) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz 48 (by decide) (by decide)).scope)))) ?_
  exact Scoped.empty

theorem resetLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (resetLog a.b) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem extraLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (extraLog a.b) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dropLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (dropLog a.b) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 132 := rfl
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 122) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack .linuxRV a.b) (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem setScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped .linuxRV a.b (setLog a.b (pointer a.input) (told a.input)) := by
  refine Scoped.append (Scoped.append (Scoped.append (put56LogScope e nz) (put64LogScope e nz)) ?_)
    (put48LogScope e nz)
  apply Scoped.append (resetLogScope e)
  split
  · exact Scoped.empty
  · exact extraLogScope e

end Quic.OnStopSending.RISCV64
