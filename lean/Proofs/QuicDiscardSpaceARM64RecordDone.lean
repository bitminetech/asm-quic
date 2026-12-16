import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64RecordGrant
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}

theorem RecordsStart.retire(h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) :
    ∃ t, RecordRun a d s (recordTrace a d) t ∧ Retired a t ∧
      (recordTrace a d).length ≤ DropSpaceRecords.stepLimit os.profile (recordData a d).r := by
  obtain ⟨es,t,run,w⟩ := h.total e z live
  obtain ⟨control,pc,status,base,conn,ptr⟩ := h.resumed e z live w
  have trace : es = recordTrace a d := w.trace
  subst es
  refine ⟨t,run,⟨control,pc,status,base,conn,ptr,?_⟩,?_⟩
  · have result := w.result.2.2
    dsimp only [DropSpaceRecords.ARM64.model,RecordsStart.call] at result
    have same : DropSpaceRecords.Registered.Mirrors t.mem.read8 (buffers a).ram
        (DropSpaceRecords.run (recordData a d).data (recordData a d).raw).1 := by
      unfold recordData
      exact result
    have out := mirror_result e.geometry (bytes_address t.mem) same
    unfold View at out
    dsimp only [recordData,recordInput,arena] at out
    dsimp only [Same,req,arena]
    exact out
  · have bound : (recordTrace a d).length ≤
        DropSpaceRecords.stepLimit (recordOS os).profile (recordData a d).r := w.steps
    rw [record_profile] at bound
    exact bound

end Quic.DiscardSpace.Machine.ARM64
