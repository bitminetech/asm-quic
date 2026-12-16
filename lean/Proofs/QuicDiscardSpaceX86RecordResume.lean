import Expected.QuicDiscardSpaceX86RecordEnv
import Proofs.QuicDiscardSpaceX86RecordFrame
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

theorem RecordsStart.resumed (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) {es : List RecordEvent}
    (w : DropSpaceRecords.Registered.Witness (DropSpaceRecords.X86_64.model (recordOS os))
      (h.call e z live) t es) :
    Control a t ∧ t.rip = linkPC (buffers a) .records ∧
    t.regs.rax = 0 ∧
    t.regs.r15 = (buffers a).state ∧
    t.regs.rbx = connection a ∧
    t.regs.r12 = pn a := by
  have abi : DropSpaceRecords.X86_64.ABI s t := w.abi
  have mem : DropSpaceRecords.X86_64.Unchanged (recordBuffers (buffers a) d) s.mem t.mem := w.frame

  have wr := record_frame e d mem
  have sp : t.regs.rsp = frame (buffers a) := by rw [abi.2.1,h.sp,BitVec.sub_add_cancel]
  have pc : t.rip = continuation (d.load .records) := w.first.2
  have status : some t.regs.rax = some (0#64) := w.result.1
  have same := abi.2.2.2
  simp only [Quic.RecordAt.X86_64.nonvolatile,Prod.mk.injEq] at same
  exact ⟨⟨abi.1,sp,record_fixed h abi,h.saved.child e.geometry wr,
    h.writes.trans (wr.weaken fun _ => child_mutable)⟩,
    pc.trans (continuation_eq (bound_calls e d) .records),Option.some.inj status,
    same.2.2.2.2.2.trans h.base,same.1.trans h.connPtr,same.2.2.1.trans h.ptr⟩

end Quic.DiscardSpace.Machine.X86_64
