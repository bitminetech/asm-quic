import Proofs.QuicRefLostARM64Byte
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



structure Gate (a : Invocation os) (s : State) : Prop extends Control a s where
  state : reg s 0 = (buffers a).state
  arg : reg s 1 = (buffers a).request
  base : reg s 19 = (buffers a).state
  refPtr : reg s 20 = frameRef a
  connPtr : reg s 21 = connection a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

structure Tagged (a : Invocation os) (s : State) : Prop extends Gate a s where
  pc : s.pc = (buffers a).entry + 40
  value : reg s 9 = (tag a).toBitVec.setWidth 64

def tagEvent (p : Buffers) (ref : Address) : Event :=
  ⟨p.entry + 36,4,[(.read,ref,1)]⟩

theorem read_tag (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry [tagEvent (buffers a) (frameRef a)] s t ∧ Tagged a t := by
  let t := scalar s 9
  have grant : Grant s 9 := by
    change s.mem.canRead (reg s 20) 1 = true
    rw [h.refPtr]
    apply h.writes.readable
    apply e.readable
    exact Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))
  have step := scalarStep (s := s) ⟨9,by decide⟩ (h.image e) h.running h.pc grant (.stop t)
  refine ⟨t,by simpa only [observe,tagEvent,h.refPtr] using step,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,?_⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 9 ((s.mem.read8 (reg s 20)).setWidth 64)).read j = _
    simp [RegFile.read,RegFile.write,n9]
  · change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  · change (s.mem.read8 (reg s 20)).setWidth 64 = _
    rw [h.refPtr,tag_read e h.stack]

end Quic.RefLost.ARM64
