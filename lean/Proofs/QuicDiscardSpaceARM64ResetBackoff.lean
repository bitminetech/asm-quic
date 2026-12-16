import Proofs.QuicDiscardSpaceARM64Reset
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
set_option maxHeartbeats 480000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem reset8 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 172 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 172,4,[(.write,connection a + 2296,8)]⟩] s t ∧
      ResetAt a t 176 (DropSpaceRecords.writeWord m ((req a).connection + 2296) 0) := by
  let p := buffers a
  have field : Field p (connection a + 2296) ((req a).connection + 2296) := pto_field a
  have pc : s.pc = p.entry + 172 := h.pc
  let t := scalar s 43
  have ptr : reg s 19 = connection a := h.connPtr
  have grant : Grant s 43 := by
    change s.mem.canWrite (reg s 19 + 2296) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (connection a + 2296) 0 := by
    exact congrArg (fun base => s.mem.write64 (base + 2296) 0) ptr
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨43,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 176
    rw [pc,BitVec.add_assoc]; rfl

end Quic.DiscardSpace.Machine.ARM64
