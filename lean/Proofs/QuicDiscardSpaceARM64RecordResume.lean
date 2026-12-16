import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64RecordFrame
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

theorem RecordsStart.resumed (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) {es : List RecordEvent}
    (w : DropSpaceRecords.Registered.Witness (DropSpaceRecords.ARM64.model (recordOS os))
      (h.call e z live) t es) :
    Control a t ∧ t.pc = linkPC (buffers a) .records ∧
    reg t 0 = 0 ∧
    reg t 27 = (buffers a).state ∧
    reg t 19 = connection a ∧
    reg t 21 = pn a := by
  have abi : DropSpaceRecords.ARM64.ABI s t := w.abi
  have mem : DropSpaceRecords.ARM64.Unchanged (recordBuffers (buffers a) d) s.mem t.mem := w.frame

  obtain ⟨store,raw⟩ := record_extra (h.call e z live) t w.first
  have frame := record_frame e d mem store
  have sp := congrArg State.sp abi.2.1
  have pc : t.pc = continuation (d.load .records) := w.first.2
  have status : some (reg t 0) = some (0#64) := w.result.1
  exact ⟨⟨abi.1,sp.trans h.sp,record_fixed h abi raw,h.saved.child e.geometry frame,
    h.writes.trans (frame.weaken fun _ => child_mutable)⟩,
    pc.trans (continuation_eq (bound_calls e d) .records),Option.some.inj status,
    (abi.2.2 27 (by decide) (by decide)).trans h.base,
    (abi.2.2 19 (by decide) (by decide)).trans h.connPtr,
    (abi.2.2 21 (by decide) (by decide)).trans h.ptr⟩

end Quic.DiscardSpace.Machine.ARM64
