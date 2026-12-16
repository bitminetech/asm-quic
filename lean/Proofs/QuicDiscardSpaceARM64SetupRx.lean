import Expected.QuicDiscardSpaceARM64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicDiscardSpaceARM64FreePoint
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
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

theorem start_rx (e : Loaded l a)
    (h : FreePoint a .receive s) : ∃ t, HandoffFree a .receive s t := by
  let p := buffers a
  let value := handle a .receive s
  have field := handle_field a .receive

  have pick : s.mem.read64 (pn a + 392) = value :=
    prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e field
  let u := scalar s 29
  let v := scalar u 30
  let w := scalar v 31
  let t := scalar w 32
  have pc0 : s.pc = p.entry + 116 := h.pc
  have pc1 : u.pc = p.entry + 120 := by
    change s.pc + 4 = _
    rw [pc0,BitVec.add_assoc];rfl
  have pc2 : v.pc = p.entry + 124 := by
    change u.pc + 4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have pc3 : w.pc = p.entry + 128 := by
    change v.pc + 4 = _
    rw [pc2,BitVec.add_assoc];rfl
  have pc4 : t.pc = p.entry + 132 := by
    change w.pc + 4 = _
    rw [pc3,BitVec.add_assoc];rfl

  have rd : Grant s 29 := by
    change s.mem.canRead (reg s 21 + 392) 8 = true
    rw [h.ptr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (field.area e.geometry)))
  have st : Grant u 30 := by
    change s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
    refine ⟨spAligned_of_mod s ?_,?_⟩
    · rw [h.sp,frame,← frame_base os]
      exact e.geometry.frame_align (initial_align e)
    · rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (frameScope e.geometry 96 8 (by decide) (by decide)))
  have mem : t.mem = putLocal p s.mem 0 value := by
    change s.mem.write64 (s.sp + 96) (s.mem.read64 (reg s 21 + 392)) = _
    rw [h.sp,h.ptr,pick];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 0 (s.mem.read64 (reg s 21 + 392))).write 1 (s.sp + 96)).write 0 (reg s 27)).read j = _
    have n1 : j ≠ 1#5 := by bv_omega
    have n0 : j ≠ 0#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n1,n0]
  obtain ⟨c,view,read⟩ := Control.localStore (t := t) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 0 (by decide) value mem h.running h.sp fixed
  have path := scalarStep (s := s) ⟨29,by decide⟩ (h.image e) h.running pc0 rd
    (scalarStep (s := u) ⟨30,by decide⟩ (h.image e) h.running pc1 st
      (scalarStep (s := v) ⟨31,by decide⟩ (c.image e) h.running pc2 trivial
        (scalarStep (s := w) ⟨32,by decide⟩ (c.image e) h.running pc3 trivial (.stop t))))
  have run : Steps p.entry (freeSetup p (pn a) .receive) s t := by
    have stp : u.sp = frame p := h.sp
    simpa only [freeSetup,observe,h.ptr,stp,localWord,slot] using path
  obtain ⟨call,entered,stack⟩ := launch_site e c .rx pc4
  refine ⟨_,run.append call,⟨entered,h.base,h.connPtr,h.ptr,h.base,?_⟩,stack.trans view,?_⟩
  · change s.sp + 96 = _
    rw [h.sp];cases os <;> rfl
  · rw [local_value e]
    exact congrArg BitVec.toNat read

end Quic.DiscardSpace.Machine.ARM64
