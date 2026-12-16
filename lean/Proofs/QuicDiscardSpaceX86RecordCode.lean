import Expected.QuicDiscardSpaceX86RecordEnv
import Proofs.QuicDiscardSpaceX86RecordFacts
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}

theorem record_stack_eq (p : Buffers) (d : Children l) :
    DropSpaceRecords.X86_64.stack (recordBuffers p d) = (recordBuffers p d).stack os.profile := by
  cases os <;> rfl

theorem RecordEnv.protect (z : RecordEnv a d) {r : Region}
    (hr : r ∈ [DropSpaceRecords.X86_64.caller (recordBuffers (buffers a) d),
      DropSpaceRecords.X86_64.recordCode (recordBuffers (buffers a) d),
      DropSpaceRecords.X86_64.spaceCode (recordBuffers (buffers a) d),
      DropSpaceRecords.X86_64.tidyCode (recordBuffers (buffers a) d)])
    (i : Nat) (hi : i < r.size) :
    ¬ mutable os.profile (buffers a) (r.base + BitVec.ofNat 64 i) := by
  obtain ⟨valid,st,stack,_⟩ := z.areas r hr
  have here := offset_in valid (show HeapFree.Registered.inside r r.base r.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rintro (hit|hit)
  · exact st _ here hit
  exact stack _ here (stack_in hit)


theorem RecordsStart.code (h : RecordsStart a s) (z : RecordEnv a d) :
    DropSpaceRecords.X86_64.Code (recordBuffers (buffers a) d) s.mem := by
  let b := recordBuffers (buffers a) d
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    exact (h.kept _ (z.protect (r := DropSpaceRecords.X86_64.caller b)
      List.mem_cons_self i hi)).trans (z.image.image i hi)
  · apply Eq.trans _ z.image.record
    unfold RecordAt.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (h.kept _ (z.protect (r := DropSpaceRecords.X86_64.recordCode b)
      (List.mem_cons_of_mem _ (List.mem_cons_self)) i (List.mem_range.mp hi)))
  · apply Eq.trans _ z.image.space
    unfold Space.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (h.kept _ (z.protect (r := DropSpaceRecords.X86_64.spaceCode b)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) i (List.mem_range.mp hi)))
  · apply Eq.trans _ z.image.tidy
    unfold RingTidy.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (h.kept _ (z.protect (r := DropSpaceRecords.X86_64.tidyCode b)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) i (List.mem_range.mp hi)))

end Quic.DiscardSpace.Machine.X86_64
