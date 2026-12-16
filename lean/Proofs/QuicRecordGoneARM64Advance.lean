import Proofs.QuicRecordGoneARM64Test
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def advanceTrace (p : Buffers) : List Event :=
  [⟨p.entry+196,4,[]⟩,⟨p.entry+200,4,[]⟩,⟨p.entry+204,4,[]⟩]

theorem advance_run (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 196) (hi : i < (frames a).length) :
    ∃ t, Steps (buffers a).entry (advanceTrace (buffers a)) s t ∧
      Cursor a t (i+1) 148 ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have dec : left a i - 1 = left a (i+1) := left_dec hi
  let u := scalar s 49
  let v := scalar u 50
  let t := scalar v 51
  have pc : s.pc = p.entry + 196 := h.pc
  have pcu : u.pc = p.entry + 200 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 204 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨49,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨50,by decide⟩ (h.image e) h.running pcu trivial
      (scalarStep (s := v) ⟨51,by decide⟩ (h.image e) h.running pcv trivial (.stop t)))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 25 (reg s 25 + 16)).write 24 (reg s 24 - 1)).read j = _
    simp [RegFile.read,RegFile.write,n25,n24]
  refine ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,
    h.detail,?_,?_⟩,fun _ _ => rfl⟩
  · change v.pc + (-56#64) = _
    rw [pcv,BitVec.add_assoc];rfl
  · change reg s 25 + 16 = _
    rw [h.cursor,ptr_inc]
  · change reg s 24 - 1 = _
    rw [h.remaining,dec]

end Quic.RecordGone.ARM64