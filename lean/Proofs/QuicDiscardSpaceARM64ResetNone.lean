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



theorem reset5 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 156 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 156,4,[]⟩,⟨(buffers a).entry + 160,4,[(.write,pn a + 48,8)]⟩] s t ∧
      ResetAt a t 164 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 48) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 48) (DiscardSpace.space (req a) + 48) := pn_field a 48 (by decide) (by decide)
  let u := scalar s 39
  have pc : u.pc = p.entry + 160 := by
    change s.pc + 4 = _
    have pc : s.pc = p.entry + 156 := h.pc
    rw [pc,BitVec.add_assoc]; rfl
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 (-1)).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9]
  let t := scalar u 40
  have ptr : reg u 21 = pn a := h.ptr
  have value : reg u 9 = -1 := rfl
  have grant : Grant u 40 := by
    change s.mem.canWrite (reg u 21 + 48) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 48) (-1) := by
    change s.mem.write64 (reg u 21 + 48) (reg u 9) = _
    rw [ptr,value]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem h.running h.sp fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨39,by decide⟩ (h.image e) h.running h.pc trivial
    (scalarStep (s := u) ⟨40,by decide⟩ (h.image e) h.running pc grant (.stop t))
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,fun _ => value,view⟩
  · simpa only [observe,ptr] using path
  · change u.pc + 4 = p.entry + 164
    rw [pc,BitVec.add_assoc]; rfl

theorem reset6 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 164 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 164,4,[(.write,pn a + 56,8)]⟩] s t ∧
      ResetAt a t 168 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 56) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 56) (DiscardSpace.space (req a) + 56) := pn_field a 56 (by decide) (by decide)
  have pc : s.pc = p.entry + 164 := h.pc
  let t := scalar s 41
  have ptr : reg s 21 = pn a := h.ptr
  have value : reg s 9 = -1 := h.ones (by decide)
  have grant : Grant s 41 := by
    change s.mem.canWrite (reg s 21 + 56) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 56) (-1) := by
    change s.mem.write64 (reg s 21 + 56) (reg s 9) = _
    rw [ptr,value]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨41,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,fun _ => value,view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 168
    rw [pc,BitVec.add_assoc]; rfl

theorem reset7 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 168 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 168,4,[(.write,pn a + 64,8)]⟩] s t ∧
      ResetAt a t 172 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 64) noneWord) := by
  let p := buffers a
  have field : Field p (pn a + 64) (DiscardSpace.space (req a) + 64) := pn_field a 64 (by decide) (by decide)
  have pc : s.pc = p.entry + 168 := h.pc
  let t := scalar s 42
  have ptr : reg s 21 = pn a := h.ptr
  have value : reg s 9 = -1 := h.ones (by decide)
  have grant : Grant s 42 := by
    change s.mem.canWrite (reg s 21 + 64) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 64) (-1) := by
    change s.mem.write64 (reg s 21 + 64) (reg s 9) = _
    rw [ptr,value]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field (-1) mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨42,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 172
    rw [pc,BitVec.add_assoc]; rfl

end Quic.DiscardSpace.Machine.ARM64
