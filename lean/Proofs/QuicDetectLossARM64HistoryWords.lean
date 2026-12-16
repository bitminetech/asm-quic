import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64TrailerAt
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

structure HistoryWords (a : Invocation os) (s : State) : Prop extends Initialized a s 216 where
  history : reg s 9 = historyPtr (buffers a) a.input.ring
  count : reg s 10 = BitVec.ofNat 64 a.input.x.history.length

def historyWordsTrace (p : Buffers) (b : Address) : List Event :=
  [⟨p.entry+204,4,[(.read,b+16,8)]⟩,⟨p.entry+208,4,[(.read,b,8)]⟩,⟨p.entry+212,4,[]⟩]

theorem historyWords_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ [])
    (h : TrailerAt a s) :
    ∃ t, Steps (buffers a).entry (historyWordsTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) s t ∧
      HistoryWords a t := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 10 (s.mem.read64 (reg s 9+16)),pc := s.pc+4}
  let v : State := {u with regs := u.regs.write 9 (u.mem.read64 (reg u 9)),pc := u.pc+4}
  let t : State := {v with regs := v.regs.write 9 (reg v 27 + reg v 9),pc := v.pc+4}
  obtain ⟨f,g⟩ := a.input.trailerFields valid ne
  have ptr : reg u 9 = trailerPtr p a.input.ring := h.trailer
  have rd : Grant s 51 := by
    change s.mem.canRead (reg s 9+16) 8 = true
    rw [h.trailer];exact h.writes.readable _ _ (e.readable _ _ (.inl (g.area e.geometry)))
  have rd' : Grant u 52 := by
    change s.mem.canRead (reg u 9) 8 = true
    rw [ptr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 208 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 212 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 216 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨51,by decide⟩ image h.running h.pc rd
      (scalarStep (s := u) ⟨52,by decide⟩ image h.running pcu rd'
        (scalarStep (s := v) ⟨53,by decide⟩ image h.running pcv trivial (.stop t)))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 10 _).write 9 _).write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]

  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,h.seeds⟩,?_,?_⟩
  · simpa only [historyWordsTrace,observe,h.trailer,ptr,p] using path
  · change reg s 27 + s.mem.read64 (reg u 9) = _
    rw [h.base,ptr];exact congrArg ((buffers a).state + ·) ((prior_word h.view e f).trans (a.input.historyBase valid ne))
  · change s.mem.read64 (reg s 9+16) = _
    rw [h.trailer];exact (prior_word h.view e g).trans (a.input.historyLength valid ne)

end Quic.DetectLoss.Machine.ARM64
