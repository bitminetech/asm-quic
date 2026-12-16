import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64StageIndex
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

def recordLaunchTrace (p : Buffers) : List Event :=
  [⟨p.entry+240,4,[]⟩,⟨p.entry+244,4,[]⟩,⟨p.entry+248,4,[]⟩]

theorem recordLaunch_run (e : Loaded l a)
    {i : Nat} (more : i < a.input.x.occupied.length) (h : Scanning a s i 240)
    (idx : getWork (buffers a) s.mem 0 = BitVec.ofNat 64 i) :
    ∃ t, Steps (buffers a).entry (recordLaunchTrace (buffers a) ++ [callEvent (buffers a) .record]) s t ∧
      RecordStart a t i := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}
  let v : State := {u with regs := u.regs.write 1 (u.sp+96),pc := u.pc+4}
  let t : State := {v with regs := v.regs.write 2 (v.sp+104),pc := v.pc+4}
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 244 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 248 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 252 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have tail : Steps p.entry [observe p.entry 61 u, observe p.entry 62 v] u t :=
    scalarStep (s := u) ⟨61,by decide⟩ image h.running pcu trivial
      (scalarStep (s := v) ⟨62,by decide⟩ image h.running pcv trivial (.stop t))
  have path := scalarStep (s := s) ⟨60,by decide⟩ image h.running h.pc trivial tail
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    have n1 : j ≠ 1#5 := fun hj => (by decide : ¬18 ≤ (1#5).toNat) (hj ▸ hi)
    have n2 : j ≠ 2#5 := fun hj => (by decide : ¬18 ≤ (2#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 0 _).write 1 _).write 2 _).read j = _
    simp [RegFile.read,RegFile.write,n0,n1,n2]
  have ct : Control a t := ⟨h.running,h.sp,fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,_⟩ := launch_site e ct .record pct
  refine ⟨_,path.append call,entered,more,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,h.connPtr,?_,?_,idx⟩
  · change s.sp+96 = _
    rw [h.sp];rfl
  · change s.sp+104 = _
    rw [h.sp];rfl

end Quic.DetectLoss.Machine.ARM64
