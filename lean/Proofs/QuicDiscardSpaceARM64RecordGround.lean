import Expected.QuicDiscardSpaceARM64RecordRun
import Proofs.QuicDropSpaceRecordsARM64Equal
import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64RecordAdmit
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

theorem retirement_equal (os : OS) :
    Equal (DropSpaceRecords.Registered.requirements (DropSpaceRecords.ARM64.model (recordOS os))) := by
  cases os with
  | linux => exact DropSpaceRecords.ARM64.linux_equal
  | macos => exact DropSpaceRecords.ARM64.macos_equal
  | windows => exact DropSpaceRecords.ARM64.windows_equal

theorem RecordsStart.total (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) :
    ∃ es t, RecordRun a d s es t ∧
      DropSpaceRecords.Registered.Witness (DropSpaceRecords.ARM64.model (recordOS os)) (h.call e z live) t es := by
  obtain ⟨t,es,w⟩ := (retirement_equal os).terminationAndBounds.1 (h.call e z live)
  exact ⟨es,t,⟨w.first,w.execution⟩,w⟩

theorem recordRaw_unique {u} (left : recordRaw a d s t) (right : recordRaw a d s u) :
    t = u := SetLossTimer.RFC9002.First.unique left right

theorem record_store_frame {m u : Memory} (h : DropSpaceRecords.ARM64.Stores m u) :
    MemoryFrame (fun _ => True) m u := by
  induction h with
  | initial => exact MemoryFrame.refl _ _
  | word _ x v ih => exact ih.trans (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem record_extra {os : DropSpaceRecords.ARM64.OS} (c : DropSpaceRecords.ARM64.Call os)
    (t : State) (ret : DropSpaceRecords.Registered.Returned
      (DropSpaceRecords.ARM64.model os) c t) :
    MemoryFrame (fun _ => True) c.s.mem t.mem ∧ t.regs.read 31 = c.s.regs.read 31 := by
  obtain ⟨u,path,post,_⟩ := (DropSpaceRecords.ARM64.simulation c).execute c.valid
  have other : DropSpaceRecords.Registered.Returned (DropSpaceRecords.ARM64.model os) c u :=
    ⟨path.until c,post.pc⟩
  have same : t = u := SetLossTimer.RFC9002.First.unique ret other
  subst t
  exact ⟨record_store_frame post.memory.stores,post.reserved⟩

end Quic.DiscardSpace.Machine.ARM64
