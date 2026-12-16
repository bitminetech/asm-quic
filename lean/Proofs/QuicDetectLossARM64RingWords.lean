import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64EmptyRing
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

structure RingWords (a : Invocation os) (s : State) : Prop extends Initialized a s 196 where
  capacity : reg s 9 = BitVec.ofNat 64 a.input.ring.capacity
  ringBase : reg s 10 = BitVec.ofNat 64 a.input.ring.base

def ringWordsTrace (p : Buffers) (c : Address) : List Event :=
  [⟨p.entry+188,4,[(.read,c+2200,8)]⟩,⟨p.entry+192,4,[(.read,c+2192,8)]⟩]

theorem ringWords_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : Initialized a s 188) :
    ∃ t, Steps (buffers a).entry (ringWordsTrace (buffers a) (connection a)) s t ∧ RingWords a t := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2200)),pc := s.pc+4}
  let t : State := {u with regs := u.regs.write 10 (u.mem.read64 (reg u 19+2192)),pc := u.pc+4}
  have f : Field p (connection a+2200) (a.input.c+2200) := a.input.connField 2200 (by decide) (by decide)
  have g : Field p (connection a+2192) (a.input.c+2192) := a.input.connField 2192 (by decide) (by decide)
  have ptr : reg u 19 = connection a := h.connPtr
  have rd : Grant s 47 := by
    change s.mem.canRead (reg s 19+2200) 8 = true
    rw [h.connPtr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have rd' : Grant u 48 := by
    change s.mem.canRead (reg u 19+2192) 8 = true
    rw [ptr];exact h.writes.readable _ _ (e.readable _ _ (.inl (g.area e.geometry)))
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 192 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 196 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨47,by decide⟩ image h.running h.pc rd
      (scalarStep (s := u) ⟨48,by decide⟩ image h.running pcu rd' (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 _).write 10 _).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]

  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,h.seeds⟩,?_,?_⟩
  · simpa only [ringWordsTrace,observe,h.connPtr,ptr] using path
  · change s.mem.read64 (reg s 19+2200) = _
    rw [h.connPtr,prior_word h.view e f];exact a.input.ringCap valid ne
  · change s.mem.read64 (reg u 19+2192) = _
    rw [ptr,prior_word h.view e g];exact a.input.ringBase valid ne

end Quic.DetectLoss.Machine.ARM64
