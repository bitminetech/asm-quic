import Proofs.QuicDiscardSpaceCompare
import Proofs.QuicDiscardSpaceARM64ReleaseTrace
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {b : Invocation os} {l' : Load os.profile} {z : Deployment l a} {z' : Deployment l' b}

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

theorem timer_plan (target : SetLossTimer.RFC9002.ARM64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.ARM64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.ARM64.linux_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.ARM64.windows_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.ARM64.macos_baseline_equal.publicControlAndAddresses

end Quic.DiscardSpace.Machine.ARM64
