import Proofs.QuicStreamFreeX86Entry
import Proofs.QuicStreamFreeResult
import Proofs.QuicStreamDropX86Release
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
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

theorem callee_exec {os : OS} {load : Load os.profile} {a : Quic.HeapFree.X86_64.Invocation}
    (entry : Quic.HeapFree.X86_64.LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (Quic.HeapFree.Registered.offsetWord (bytes a.initial.mem)
      (Quic.HeapFree.X86_64.buffers load.actualEntry a)) = some b) :
    let p := Quic.HeapFree.X86_64.buffers load.actualEntry a
    ∃ t, Quic.HeapFree.X86_64.Steps load.actualEntry
      (Quic.HeapFree.X86_64.releaseTrace p a.heap b) a.initial t ∧
      t.rip = returnPC load ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧
      ambient t = ambient a.initial ∧
      bytes t.mem = Quic.HeapFree.Registered.outputBytes (bytes a.initial.mem) p a.heap := by
  cases os
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.X86_64.release_execution (os := .linux) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.X86_64.release_execution (os := .windows) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.X86_64.release_execution (os := .macos) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩

theorem Framed.after_heap {m : Bytes} (f : Framed a s)
    (h : Updated (buffers a) (bytes s.mem) (bytes t.mem) m) : Framed a t := by
  intro v no
  have eq := h.outside v (fun hit => no (.inl hit))
  have byte : UInt8.ofBitVec (t.mem.read v) = UInt8.ofBitVec (s.mem.read v) :=
    (Quic.StreamAdvance.X86_64.bytes_address _ v).symm.trans
      (eq.trans (Quic.StreamAdvance.X86_64.bytes_address _ v))
  exact (congrArg UInt8.toBitVec byte).trans (f _ no)

theorem callee_check {rx : Bool} {child : Quic.HeapFree.X86_64.Invocation}
    (h : Quic.HeapFree.X86_64.LoadedEntry (a.calls.release rx) child)
    (initial : child.initial = s) (extent : child.extent = a.extent)
    (read : child.readable = a.readable) (write : child.writable = a.writable)
    (exec : child.executable = a.executable) :
    check a .heap s := by
  intro _
  refine ⟨child,initial,extent,read,write,exec,?_⟩
  cases rx
  · exact Or.inl h
  · exact Or.inr h

end Quic.StreamFree.X86_64
