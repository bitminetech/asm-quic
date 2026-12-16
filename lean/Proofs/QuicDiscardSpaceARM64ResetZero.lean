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



theorem reset0 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 136 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 136,4,[(.write,pn a + 368,8)]⟩] s t ∧
      ResetAt a t 140 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 368) 0) := by
  let p := buffers a
  have field : Field p (pn a + 368) (DiscardSpace.space (req a) + 368) := pn_field a 368 (by decide) (by decide)
  have pc : s.pc = p.entry + 136 := h.pc
  let t := scalar s 34
  have ptr : reg s 21 = pn a := h.ptr
  have grant : Grant s 34 := by
    change s.mem.canWrite (reg s 21 + 368) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 368) 0 := by
    change s.mem.write64 (reg s 21 + 368) 0 = _
    rw [ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨34,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 140
    rw [pc,BitVec.add_assoc]; rfl

theorem reset1 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 140 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 140,4,[(.write,pn a + 392,8)]⟩] s t ∧
      ResetAt a t 144 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 392) 0) := by
  let p := buffers a
  have field : Field p (pn a + 392) (DiscardSpace.space (req a) + 392) := pn_field a 392 (by decide) (by decide)
  have pc : s.pc = p.entry + 140 := h.pc
  let t := scalar s 35
  have ptr : reg s 21 = pn a := h.ptr
  have grant : Grant s 35 := by
    change s.mem.canWrite (reg s 21 + 392) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 392) 0 := by
    change s.mem.write64 (reg s 21 + 392) 0 = _
    rw [ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨35,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 144
    rw [pc,BitVec.add_assoc]; rfl

theorem reset2 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 144 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 144,4,[(.write,pn a + 376,8)]⟩] s t ∧
      ResetAt a t 148 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 376) 0) := by
  let p := buffers a
  have field : Field p (pn a + 376) (DiscardSpace.space (req a) + 376) := pn_field a 376 (by decide) (by decide)
  have pc : s.pc = p.entry + 144 := h.pc
  let t := scalar s 36
  have ptr : reg s 21 = pn a := h.ptr
  have grant : Grant s 36 := by
    change s.mem.canWrite (reg s 21 + 376) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 376) 0 := by
    change s.mem.write64 (reg s 21 + 376) 0 = _
    rw [ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨36,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 148
    rw [pc,BitVec.add_assoc]; rfl

theorem reset3 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 148 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 148,4,[(.write,pn a + 384,8)]⟩] s t ∧
      ResetAt a t 152 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 384) 0) := by
  let p := buffers a
  have field : Field p (pn a + 384) (DiscardSpace.space (req a) + 384) := pn_field a 384 (by decide) (by decide)
  have pc : s.pc = p.entry + 148 := h.pc
  let t := scalar s 37
  have ptr : reg s 21 = pn a := h.ptr
  have grant : Grant s 37 := by
    change s.mem.canWrite (reg s 21 + 384) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 384) 0 := by
    change s.mem.write64 (reg s 21 + 384) 0 = _
    rw [ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨37,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 152
    rw [pc,BitVec.add_assoc]; rfl

theorem reset4 (e : Loaded l a) {m : Bytes} (h : ResetAt a s 152 m) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 152,4,[(.write,pn a + 40,8)]⟩] s t ∧
      ResetAt a t 156 (DropSpaceRecords.writeWord m (DiscardSpace.space (req a) + 40) 0) := by
  let p := buffers a
  have field : Field p (pn a + 40) (DiscardSpace.space (req a) + 40) := pn_field a 40 (by decide) (by decide)
  have pc : s.pc = p.entry + 152 := h.pc
  let t := scalar s 38
  have ptr : reg s 21 = pn a := h.ptr
  have grant : Grant s 38 := by
    change s.mem.canWrite (reg s 21 + 40) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (pn a + 40) 0 := by
    change s.mem.write64 (reg s 21 + 40) 0 = _
    rw [ptr]
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view field 0 mem h.running h.sp h.fixed
  rw [word_bytes] at view
  have path := scalarStep (s := s) ⟨38,by decide⟩ (h.image e) h.running pc grant (.stop t)
  refine ⟨t,?_,c,?_,h.base,h.connPtr,h.ptr,(by intro no; omega),view⟩
  · simpa only [observe,ptr] using path
  · change s.pc + 4 = p.entry + 156
    rw [pc,BitVec.add_assoc]; rfl

end Quic.DiscardSpace.Machine.ARM64
