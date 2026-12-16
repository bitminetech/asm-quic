import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64ChildFrame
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
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}

theorem record_frame (e : Loaded l a) (d : Children l)
    (mem : DropSpaceRecords.ARM64.Unchanged (recordBuffers (buffers a) d) s.mem t.mem)
    (store : MemoryFrame (fun _ => True) s.mem t.mem)
    : MemoryFrame (childWrite os.profile (buffers a)) s.mem t.mem := by

  refine ⟨?_,store.perm,store.readable⟩
  intro v away
  have out : ¬ (DropSpaceRecords.ARM64.stack (recordBuffers (buffers a) d)).Contains v := by
    rw [record_stack_eq]
    exact fun hit => away (record_child e.geometry d hit)
  simp only [Memory.read8,mem v (fun st => away (.inl st)) out]

theorem record_fixed (h : RecordsStart a s) (abi : DropSpaceRecords.ARM64.ABI s t)
    (raw : t.regs.read 31 = s.regs.read 31) : Fixed a t := by
  refine ⟨(congrArg State.vregs abi.2.1).trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
  refine Eq.trans ?_ (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  have either : j = 18#5 ∨ j = 31#5 := by bv_omega
  rcases either with rfl | rfl
  · exact abi.2.2 18 (by decide) (by decide)
  · exact raw

end Quic.DiscardSpace.Machine.ARM64
