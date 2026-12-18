import Proofs.QuicFrameCloseRISCV64DrainFrame
import Proofs.QuicFrameCloseScope
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 160) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b]
  exact e.geometry.frameWord (by exact bound) pos

theorem chooseLogScope (e : Loaded load a) : Scoped .linuxRV a.b (chooseLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset e.geometry.event (d := 16) (by change 16+8 ≤ 24;decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 74) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem connectLogScope (e : Loaded load a) : Scoped .linuxRV a.b (connectLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem drainLogScope (e : Loaded load a) : Scoped .linuxRV a.b (drainLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem afterDrainLogScope (e : Loaded load a) : Scoped .linuxRV a.b (afterDrainLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tooLongLogScope (e : Loaded load a) : Scoped .linuxRV a.b (tooLongLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLengthLogScope (e : Loaded load a) : Scoped .linuxRV a.b (checkLengthLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset e.geometry.event (d := 8) (by change 8+8 ≤ 24;decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 136 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 128 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 54) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem markLogScope (e : Loaded load a) : Scoped .linuxRV a.b (markLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (reasonCell e.geometry)))) ?_
  exact Scoped.empty

theorem shiftLogScope (e : Loaded load a) : Scoped .linuxRV a.b (shiftLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) : Scoped .linuxRV a.b (pushLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 0 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 8 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 16 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 24 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 40 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 56 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 64 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 72 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 80 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 88 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 96 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem decoderLogScope (e : Loaded load a) : Scoped .linuxRV a.b (decoderLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) : Scoped .linuxRV a.b (exitLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 90) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 0 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 8 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 94) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 16 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 32 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 48 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 64 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 72 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 80 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 88 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 96 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkStatusLogScope (e : Loaded load a) : Scoped .linuxRV a.b (checkStatusLog a.b) := by
  have len : (a.b.code .linuxRV).size = 122 := rfl
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem entryLogScope (e : Loaded load a) : Scoped .linuxRV a.b (entryLog a.b) :=
  ((pushLogScope e).append (connectLogScope e)).append (decoderLogScope e)

theorem peerLogScope (e : Loaded load a) : Scoped .linuxRV a.b (peerLog a.b) := by
  apply (chooseLogScope e).append
  split
  · exact shiftLogScope e
  · exact Scoped.empty

theorem acceptLogScope (e : Loaded load a) : Scoped .linuxRV a.b (acceptLog a.b) :=
  ((markLogScope e).append (peerLogScope e)).append (drainLogScope e)

end Quic.FrameClose.RISCV64
