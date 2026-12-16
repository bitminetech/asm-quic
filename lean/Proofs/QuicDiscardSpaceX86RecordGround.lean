import Expected.QuicDiscardSpaceX86RecordRun
import Proofs.QuicDropSpaceRecordsX86Equal
import Expected.QuicDiscardSpaceX86RecordEnv
import Proofs.QuicDiscardSpaceX86RecordAdmit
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

theorem retirement_equal (os : OS) :
    Equal (DropSpaceRecords.Registered.requirements (DropSpaceRecords.X86_64.model (recordOS os))) := by
  cases os with
  | linux => exact DropSpaceRecords.X86_64.linux_equal
  | macos => exact DropSpaceRecords.X86_64.macos_equal
  | windows => exact DropSpaceRecords.X86_64.windows_equal

theorem RecordsStart.total (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) :
    ∃ es t, RecordRun a d s es t ∧
      DropSpaceRecords.Registered.Witness (DropSpaceRecords.X86_64.model (recordOS os)) (h.call e z live) t es := by
  obtain ⟨t,es,w⟩ := (retirement_equal os).terminationAndBounds.1 (h.call e z live)
  exact ⟨es,t,⟨w.first,w.execution⟩,w⟩

theorem recordRaw_unique {u} (left : recordRaw a d s t) (right : recordRaw a d s u) :
    t = u := SetLossTimer.RFC9002.First.unique left right

end Quic.DiscardSpace.Machine.X86_64
