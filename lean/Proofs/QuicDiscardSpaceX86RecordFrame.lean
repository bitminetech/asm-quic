import Expected.QuicDiscardSpaceX86RecordEnv
import Proofs.QuicDiscardSpaceX86ChildFrame
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}

theorem record_frame (e : Loaded l a) (d : Children l)
    (mem : DropSpaceRecords.X86_64.Unchanged (recordBuffers (buffers a) d) s.mem t.mem)
    : MemoryFrame (childWrite os.profile (buffers a)) s.mem t.mem := by

  intro v away
  apply mem v (fun st => away (.inl st))
  intro inside
  apply away
  apply record_child e.geometry d
  rw [← record_stack_eq]
  exact ⟨inside.1,Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left (by decide : 112 ≤ 120) _)⟩

theorem record_fixed (h : RecordsStart a s) (abi : DropSpaceRecords.X86_64.ABI s t) :
    Fixed a t := by
  have same := abi.2.2.1
  simp only [Quic.RecordAt.X86_64.ambient,Prod.mk.injEq] at same
  refine Eq.trans ?_ h.fixed
  simp only [ambient,Prod.mk.injEq]
  exact ⟨same.2.2.2.2.2,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1⟩

end Quic.DiscardSpace.Machine.X86_64
