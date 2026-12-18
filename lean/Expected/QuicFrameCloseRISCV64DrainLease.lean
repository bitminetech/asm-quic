import Expected.QuicFrameCloseRISCV64Children

noncomputable section
namespace Quic.FrameClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered

/-- Ordinary fetch, translation and RAM permissions under the preserved
    platform mapping. Argument values and the actual register handoff
    are proved separately at both calls. -/
structure DrainLease (a : Invocation) : Prop where
  clockLinear : ∀ i < 8, a.physical (a.b.now + BitVec.ofNat 64 i) =
    a.physical a.b.now + BitVec.ofNat 64 i
  drain : ∀ s, PlatformFrame a s →
    Quic.ConnDrain.RISCV64.Boundary (drainState a s).placement (drainState a s).call
  timer : ∀ s, PlatformFrame a s →
    Quic.CloseTimer.RISCV64.Boundary (drainState a s).placement
      (Quic.ConnDrain.RISCV64.timerAt (drainState a s).call (put s .PC a.b.timer))
  clock : ∀ s, PlatformFrame a s →
    ∀ m, Quic.ConnDrain.RISCV64.FrontFrame (drainState a s).placement (drainState a s).call m →
    Quic.CloseTimer.RISCV64.Boundary (drainState a s).placement (Quic.ConnDrain.RISCV64.timerAt (drainState a s).call m)
  period : ∀ s, PlatformFrame a s →
    ∀ m, Quic.ConnDrain.RISCV64.FrontFrame (drainState a s).placement (drainState a s).call m →
    Nonempty (Quic.CloseTimer.RISCV64.LeafRAM (drainState a s).placement (Quic.ConnDrain.RISCV64.timerAt (drainState a s).call m))

end Quic.FrameClose.RISCV64
