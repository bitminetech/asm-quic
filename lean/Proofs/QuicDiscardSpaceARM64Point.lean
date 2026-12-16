import Proofs.QuicDiscardSpaceARM64Flags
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
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


structure Pointed (a : Invocation os) (s : State) (off : Nat) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 (off)
  base : reg s 27 = (buffers a).state
  request : reg s 20 = ((buffers a).request)
  connPtr : reg s 19 = (connection a)
  view : View (buffers a) (arena a s) (arena a a.initial)
  ptr : reg s 21 = pn a
  success : reg s 0 = 0

def pointTrace (p : Buffers) : List Event :=
  [⟨p.entry + 56,4,[(.read,frame p + 96,8)]⟩,⟨p.entry + 60,4,[]⟩]

theorem point_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (pointTrace (buffers a)) s t ∧ Pointed a t 64 := by
  let p := buffers a

  let u := scalar s 14
  let t := scalar u 15
  have rd : s.mem.read64 (frame p + 96) = spaceResult a := h.result
  have pc : u.pc = p.entry + 60 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have grant : Grant s 14 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp,frame,← frame_base os]
      exact e.geometry.frame_align (initial_align e)
    · rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 96 8 (by decide) (by decide))))))
  have path := scalarStep (s := s) ⟨14,by decide⟩ (h.image e) h.running h.pc grant
    (scalarStep (s := u) ⟨15,by decide⟩ (h.image e) h.running pc trivial (.stop t))
  refine ⟨t,?_,⟨h.running,h.sp,?_,h.saved,h.writes⟩,?_,
    h.base,h.request,h.connPtr,h.view,?_,h.success⟩
  · simpa only [pointTrace,observe,h.sp] using path
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 21 (s.mem.read64 (s.sp + 96))).write 21
      (reg s 19 + s.mem.read64 (s.sp + 96))).read j = _
    simp [RegFile.read,RegFile.write,n21]
  · change u.pc + 4 = p.entry + 64
    rw [pc,BitVec.add_assoc];rfl
  · change reg s 19 + s.mem.read64 (s.sp+96) = _
    rw [h.sp,rd,h.connPtr];rfl

end Quic.DiscardSpace.Machine.ARM64
