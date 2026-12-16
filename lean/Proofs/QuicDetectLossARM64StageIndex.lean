import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Work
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

def stageIndexTrace (p : Buffers) : List Event :=
  [⟨p.entry+232,4,[]⟩,⟨p.entry+236,4,[(.write,frame p+96,8)]⟩]

theorem stageIndex_run (e : Loaded l a)
    {i : Nat} (h : Scanning a s i 232) :
    ∃ t, Steps (buffers a).entry (stageIndexTrace (buffers a)) s t ∧ Scanning a t i 240 ∧
      getWork (buffers a) t.mem 0 = BitVec.ofNat 64 i := by
  let p := buffers a
  let val := BitVec.ofNat 64 i
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  let u : State := {s with regs := s.regs.write 0 (reg s 24),pc := s.pc+4}
  let t : State := {u with mem := s.mem.write64 (u.sp+96) (reg u 0),pc := u.pc+4}
  have image := h.toControl.image e
  have sp : u.sp = frame p := h.sp
  have grant : Grant u 59 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canWrite (u.sp+96) 8 = true
      rw [sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room e.geometry 96 8 (by decide) (by decide)))
  have pcu : u.pc = p.entry + 236 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 240 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨58,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := u) ⟨59,by decide⟩ image h.running pcu grant (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 0 _).read j = _
    simp [RegFile.read,RegFile.write,n0]

  have mem : t.mem = putWork p s.mem 0 val := by
    change s.mem.write64 (u.sp+96) (reg s 24) = _
    rw [sp,h.cursor];rfl
  obtain ⟨ct,view,rd⟩ := Control.workStore (t := t) e h.toControl same 0 (by decide)
    val mem h.running h.sp fixed
  have keep (j : Nat) (fit : j+8 ≤ 176) (apart : 96+8 ≤ j ∨ j+8 ≤ 96) :
      t.mem.read64 (slot p j) = s.mem.read64 (slot p j) := by
    rw [mem]
    exact work_keep e.geometry _ 0 j (by decide) fit apart val
  refine ⟨t,?_,⟨ct,pct,h.bound,h.progress.reframe view,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    (keep 144 (by decide) (by decide)).trans h.first,
    (keep 152 (by decide) (by decide)).trans h.last,
    (keep 160 (by decide) (by decide)).trans h.span,
    (keep 128 (by decide) (by decide)).trans h.history,
    (keep 136 (by decide) (by decide)).trans h.remaining⟩,rd⟩
  simpa only [stageIndexTrace,observe,sp] using path

end Quic.DetectLoss.Machine.ARM64
