import Proofs.QuicDiscardSpaceCompare
import Proofs.QuicDiscardSpaceRISCV64ReleaseTrace
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {b : Invocation} {l' : Load .linuxRV} {z : Deployment l a} {z' : Deployment l' b}

set_option maxHeartbeats 400000
theorem timer_limit (e : Loaded l a) : (req a).connection + 2520 ≤ 2^64 := by
  have area := a.input.toNode.range.2
  have room := a.input.heap.containsHeap.2
  change a.input.heap.start + HeapAlloc.blockBytes a.input.heap.top ≤ (buffers a).extent at room
  have top : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
  change (req a).connection + 2520 ≤ a.input.heap.start at area
  omega

theorem timer_entry_same (le : Loaded l a) (re : Loaded l' b) (same : Agrees a.input b.input) :
    z.timer.load.base = z'.timer.load.base :=
  (timer_target le z.timer).1.trans ((congrArg (fun p => childEntry p .timer) same.buffers).trans
    (timer_target re z'.timer).1.symm)

theorem timer_plan (target : SetLossTimer.RFC9002.RISCV64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.RISCV64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.RISCV64.linux_baseline_equal.publicControlAndAddresses

end Quic.DiscardSpace.Machine.RISCV64
