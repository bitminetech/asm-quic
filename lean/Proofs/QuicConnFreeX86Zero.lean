import Proofs.QuicConnFreeX86Effect
import Proofs.QuicConnFreeResult
import Proofs.QuicStreamDropX86Release
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapFree.Registered (returnPC)
open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap viewAfter)
open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree.X86_64 (preserved ambient)

open Quic.StreamFree (shape)

theorem callee_zero {os : OS} {load : Load os.profile} {a : Quic.HeapFree.X86_64.Invocation}
    (entry : Quic.HeapFree.X86_64.LoadedEntry load a)
    (pick : Quic.HeapFree.Registered.offsetWord (bytes a.initial.mem)
      (Quic.HeapFree.X86_64.buffers load.actualEntry a) = 0) :
    let p := Quic.HeapFree.X86_64.buffers load.actualEntry a
    ∃ t, Quic.HeapFree.X86_64.Steps load.actualEntry
      (Quic.HeapFree.X86_64.zeroTrace p) a.initial t ∧
      t.rip = returnPC load ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧
      ambient t = ambient a.initial ∧
      bytes t.mem = Quic.HeapFree.Registered.outputBytes (bytes a.initial.mem) p a.heap := by
  cases os
  · obtain ⟨t, path, abi, _, result, _⟩ := Quic.HeapFree.X86_64.zero_execution (os := .linux) entry pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, by
      rw [Quic.HeapFree.Registered.output_zero pick,result]⟩
  · obtain ⟨t, path, abi, _, result, _⟩ := Quic.HeapFree.X86_64.zero_execution (os := .windows) entry pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, by
      rw [Quic.HeapFree.Registered.output_zero pick,result]⟩
  · obtain ⟨t, path, abi, _, result, _⟩ := Quic.HeapFree.X86_64.zero_execution (os := .macos) entry pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, by
      rw [Quic.HeapFree.Registered.output_zero pick,result]⟩

theorem zero_path (e : Loaded load a) (ok : check a .heap s)
    {rx : Site} (run : Quic.HeapFree.X86_64.Steps (buffers a).heapEntry
      (Quic.HeapFree.X86_64.zeroTrace (heapArgs (buffers a) rx)) s t) :
    Runs a (Quic.HeapFree.X86_64.zeroTrace (heapArgs (buffers a) rx)) s t := by
  refine heap_steps e run (fun _ _ _ _ => ok) ?_
  simp [heapArgs, Quic.HeapFree.X86_64.zeroTrace, Quic.HeapFree.X86_64.plain, Quic.HeapFree.X86_64.addr]

end Quic.ConnFree.X86_64
