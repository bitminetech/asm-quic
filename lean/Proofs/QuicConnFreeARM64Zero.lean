import Proofs.QuicConnFreeARM64Effect
import Proofs.QuicConnFreeResult
import Proofs.QuicStreamDropARM64Release
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapFree.Registered (returnPC)
open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap viewAfter)
open Quic.HeapAlloc (Heap Block)

open Quic.StreamFree (shape)

theorem callee_zero {os : OS} {load : Load os.profile} {a : Quic.HeapFree.ARM64.Invocation}
    (entry : Quic.HeapFree.ARM64.LoadedEntry load a)
    (pick : Quic.HeapFree.Registered.offsetWord (bytes a.initial.mem)
      (Quic.HeapFree.ARM64.buffers load.actualEntry a) = 0) :
    let p := Quic.HeapFree.ARM64.buffers load.actualEntry a
    ∃ t, Quic.HeapFree.ARM64.Steps load.actualEntry
      (Quic.HeapFree.ARM64.zeroTrace p) a.initial t ∧
      t.pc = returnPC load ∧ t.sp = a.initial.sp ∧ t.status = .Running ∧
      (∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = a.initial.regs.read j) ∧
      t.vregs = a.initial.vregs ∧
      bytes t.mem = Quic.HeapFree.Registered.outputBytes (bytes a.initial.mem) p a.heap ∧
      ∀ event ∈ Quic.HeapFree.ARM64.zeroTrace p, Quic.HeapFree.Registered.permitted p Quic.HeapFree.ARM64.image.length 0 event := by
  cases os
  · obtain ⟨t, path, abi, _, result, scope⟩ := Quic.HeapFree.ARM64.zero_execution (os := .linux) entry pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, by
      rw [Quic.HeapFree.Registered.output_zero pick,result],scope⟩
  · obtain ⟨t, path, abi, _, result, scope⟩ := Quic.HeapFree.ARM64.zero_execution (os := .windows) entry pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, by
      rw [Quic.HeapFree.Registered.output_zero pick,result],scope⟩
  · obtain ⟨t, path, abi, _, result, scope⟩ := Quic.HeapFree.ARM64.zero_execution (os := .macos) entry pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, by
      rw [Quic.HeapFree.Registered.output_zero pick,result],scope⟩

theorem zero_path (e : Loaded load a) (ok : check a .heap s)
    {rx : Site} (run : Quic.HeapFree.ARM64.Steps (buffers a).heapEntry
      (Quic.HeapFree.ARM64.zeroTrace (heapArgs (buffers a) rx)) s t) :
    Runs a (Quic.HeapFree.ARM64.zeroTrace (heapArgs (buffers a) rx)) s t := by
  refine heap_steps e run (fun _ _ _ _ => ok) ?_
  simp [heapArgs, Quic.HeapFree.ARM64.zeroTrace, Quic.HeapFree.ARM64.pcAt]

end Quic.ConnFree.ARM64
