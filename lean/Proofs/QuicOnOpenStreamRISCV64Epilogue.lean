import Proofs.QuicOnOpenStreamRISCV64Plan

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

theorem return_scope (e : Loaded load a) : Scoped .linuxRV a.b (exitLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  have cell53 : inside (a.b.stack .linuxRV) (frameBase a.b + 0) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 0) (w := 8)
      (by decide) (by decide))
  have cell54 : inside (a.b.stack .linuxRV) (frameBase a.b + 8) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 8) (w := 8)
      (by decide) (by decide))
  have cell55 : inside (a.b.stack .linuxRV) (frameBase a.b + 16) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 16) (w := 8)
      (by decide) (by decide))
  have cell56 : inside (a.b.stack .linuxRV) (frameBase a.b + 24) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 24) (w := 8)
      (by decide) (by decide))
  have cell57 : inside (a.b.stack .linuxRV) (frameBase a.b + 32) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 32) (w := 8)
      (by decide) (by decide))
  have cell58 : inside (a.b.stack .linuxRV) (frameBase a.b + 40) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 40) (w := 8)
      (by decide) (by decide))
  have cell59 : inside (a.b.stack .linuxRV) (frameBase a.b + 48) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 48) (w := 8)
      (by decide) (by decide))
  have cell60 : inside (a.b.stack .linuxRV) (frameBase a.b + 56) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 56) (w := 8)
      (by decide) (by decide))
  have cell61 : inside (a.b.stack .linuxRV) (frameBase a.b + 64) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 64) (w := 8)
      (by decide) (by decide))
  have cell62 : inside (a.b.stack .linuxRV) (frameBase a.b + 72) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 72) (w := 8)
      (by decide) (by decide))
  refine Scoped.cons (e.geometry.observed (d := 134) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell53)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell54)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 138) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell55)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell56)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 142) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell57)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell58)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell59)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell60)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 150) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell61)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell62)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnOpenStream.RISCV64
