import Proofs.QuicDetectLossARM64Clear
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

structure AckState (a : Invocation os) (s : State) (off : Nat) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  view : View (buffers a) (arena a s) (clearView a)
  number : reg s 25 = largest a

def readTrace (p : Buffers) (ptr : Address) : List Event :=
  [⟨p.entry+92,4,[(.read,ptr+16,8)]⟩]

theorem ack_read (e : Loaded l a) (h : Reset a s) :
    ∃ t, Steps (buffers a).entry (readTrace (buffers a) (spacePtr a)) s t ∧ AckState a t 96 := by
  let p := buffers a
  let t : State := {s with regs := s.regs.write 25 (s.mem.read64 (reg s 21+16)), pc := s.pc+4}
  have rd : Grant s 23 := by
    change s.mem.canRead (reg s 21+16) 8 = true
    rw [h.ptr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl ((ack_field a).area e.geometry)))
  have path := scalarStep (s := s) ⟨23,by decide⟩ (h.toControl.image e) h.running h.pc rd (.stop t)
  have num : reg t 25 = largest a := by
    change s.mem.read64 (reg s 21+16) = _
    rw [h.ptr,prior_word h.view e (ack_field a)]
    exact cleared_number _ _ _
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 25 _).read j = _
    simp [RegFile.read,RegFile.write,n25]
  refine ⟨t,?_,⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,num⟩
  · simpa only [readTrace,observe,h.ptr] using path
  · change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl

end Quic.DetectLoss.Machine.ARM64
