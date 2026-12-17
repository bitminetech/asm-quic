import Proofs.QuicOnOpenStreamRISCV64Exit
import Proofs.QuicOnOpenStreamScope

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem entry_scope (e : Loaded load a) : Scoped .linuxRV a.b (entryLog a.b) := by
  have g := e.geometry
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  have frameSize : Registered.frame .linuxRV = 160 := by rfl
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have w1 : inside (a.b.scratch .linuxRV) (frameBase a.b + 0) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 0) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w1))) ?_
  have w2 : inside (a.b.scratch .linuxRV) (frameBase a.b + 8) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 8) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w2))) ?_
  have w3 : inside (a.b.scratch .linuxRV) (frameBase a.b + 16) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 16) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w3))) ?_
  have w4 : inside (a.b.scratch .linuxRV) (frameBase a.b + 24) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 24) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w4))) ?_
  have w5 : inside (a.b.scratch .linuxRV) (frameBase a.b + 32) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 32) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 10) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w5))) ?_
  have w6 : inside (a.b.scratch .linuxRV) (frameBase a.b + 40) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 40) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w6))) ?_
  have w7 : inside (a.b.scratch .linuxRV) (frameBase a.b + 48) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 48) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 14) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w7))) ?_
  have w8 : inside (a.b.scratch .linuxRV) (frameBase a.b + 56) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 56) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w8))) ?_
  have w9 : inside (a.b.scratch .linuxRV) (frameBase a.b + 64) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 64) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 18) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr w9))) ?_
  have w10 : inside (a.b.scratch .linuxRV) (frameBase a.b + 72) 8 := by
    rw [frame_eq a.b]
    exact g.frameWord (off := 72) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w10))) ?_
  refine Scoped.cons (g.observed (d := 22) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 34) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnOpenStream.RISCV64
