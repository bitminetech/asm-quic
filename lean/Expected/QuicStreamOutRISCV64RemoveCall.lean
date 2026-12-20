import Expected.QuicRangesRemoveRISCV64Trace
import Expected.QuicStreamOutRemoveCall
import Expected.QuicStreamOutRISCV64Platform

noncomputable section
namespace Quic.StreamOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region Address)
open Quic.StreamOut.Registered

abbrev RemoveLog := List RangesRemove.RISCV64.Event

def removeContext (a : Invocation) (s : RAMMachine) : RangesRemove.RISCV64.RunContext :=
  ⟨s,a.b.child .remove,a.b.stream+128,a.b.fp .linuxRV+112,a.physical,a.footprint⟩

structure RemoveImage (a : Invocation) : Prop where
  text : RemoveText .linuxRV a.b
  aligned : (a.b.child .remove).toNat % 4 = 0
  linear : ∀ i < 72, a.physical (a.b.stream+128 + BitVec.ofNat 64 i) =
    a.physical (a.b.stream+128) + BitVec.ofNat 64 i
  backing : (Region.mk (a.physical (a.b.stream+128)) 72).Valid
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ RangesRemove.RISCV64.sites,
    InitialFetchGranules ((removeContext a s).map s) s
      (a.b.child .remove + BitVec.ofNat 64 i)
      (RangesRemove.RISCV64.halfword i) (RangesRemove.RISCV64.halfword (i+2))

def removeChildren (a : Invocation) (rest : Children RAMMachine) :=
  withRemove rest (fun s t =>
    let c := removeContext a s
    RangesRemove.RISCV64.Traced c (RangesRemove.RISCV64.callTrace c) s t)
    fun s t (es : RemoveLog) =>
      let c := removeContext a s
      RangesRemove.RISCV64.Platform c ∧ s.regs.get? .PC = some c.base ∧
      s.regs.get? .x10 = some c.space ∧ s.regs.get? .x11 = some c.indexPtr ∧
      es = RangesRemove.RISCV64.callTrace c ∧ RangesRemove.RISCV64.Traced c es s t

end Quic.StreamOut.RISCV64
