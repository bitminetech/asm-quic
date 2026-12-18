import Proofs.QuicFrameCloseRISCV64DrainReady
import Expected.QuicFrameCloseRISCV64DrainLease
import Proofs.QuicFrameCloseDrainLink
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

theorem timerAddress (e : Loaded load a) :
    a.b.timer - Quic.ConnDrain.RISCV64.timerDistance = a.b.drain := by
  rw [e.located.timer,e.located.drain]
  unfold ConnDrain.Linked.Load.timer ConnDrain.Linked.Load.base
  rw [a.calls.drain.fixedELF (by decide)]
  rfl

theorem periodAddress (e : Loaded load a) :
    a.b.timer - 0x150 = a.b.period := by
  rw [e.located.timer,e.located.period]
  unfold ConnDrain.Linked.Load.timer ConnDrain.Linked.Load.pto
  rw [a.calls.drain.fixedELF (by decide)]
  rfl

theorem drainRegion (a : Invocation) : a.b.drainCode ∈ a.b.images .linuxRV := by
  simp [Buffers.images]

theorem drainSize (a : Invocation) : Quic.ConnDrain.RISCV64.bytes.length ≤ a.b.drainCode.size := by
  change Quic.ConnDrain.RISCV64.bytes.length ≤ 96
  decide +kernel

theorem drainExtent (e : Loaded load a) :
    a.b.drain.toNat + Quic.ConnDrain.RISCV64.bytes.length ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (drainSize a) _) (e.geometry.executable (drainRegion a))

theorem timerRegion (a : Invocation) : a.b.timerCode ∈ a.b.images .linuxRV := by
  simp [Buffers.images]

theorem timerSize (a : Invocation) : Quic.CloseTimer.RISCV64.bytes.length ≤ a.b.timerCode.size := by
  change Quic.CloseTimer.RISCV64.bytes.length ≤ 144
  decide +kernel

theorem timerExtent (e : Loaded load a) :
    a.b.timer.toNat + Quic.CloseTimer.RISCV64.bytes.length ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (timerSize a) _) (e.geometry.executable (timerRegion a))

theorem periodRegion (a : Invocation) : a.b.periodCode ∈ a.b.images .linuxRV := by
  simp [Buffers.images]

theorem periodSize (a : Invocation) : Quic.PTOPeriodUncapped.RISCV64.bytes.length ≤ a.b.periodCode.size := by
  change Quic.PTOPeriodUncapped.RISCV64.bytes.length ≤ 128
  decide +kernel

theorem periodExtent (e : Loaded load a) :
    a.b.period.toNat + Quic.PTOPeriodUncapped.RISCV64.bytes.length ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (periodSize a) _) (e.geometry.executable (periodRegion a))

theorem drainReturn (e : Loaded load a) (h : DrainReady a s) :
    s.regs.get? .x1 = some (a.calls.drain.returnPC) := by
  rw [← e.located.resume,h.link]
  rfl


end Quic.FrameClose.RISCV64
