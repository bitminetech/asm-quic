import Proofs.QuicDetectLossARM64SizeTest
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
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def skipCCTrace (p : Buffers) : List Event := [⟨p.entry+540,4,[]⟩]

theorem skipCC (e : Loaded l a) (h : Control a s)
    (pc : s.pc = (buffers a).entry+540) (zero : reg s 26 = 0) :
    ∃ t, Steps (buffers a).entry (skipCCTrace (buffers a)) s t ∧
      Control a t ∧ t.pc = (buffers a).entry+564 ∧ t.mem = s.mem := by
  let p := buffers a
  have eq : scalar s 135 = s.setPC (s.pc+24) := by
    have z : s.readReg64 (.gpr 26#5) = 0#64 := zero
    change (program 0).evalInst (.cbz .W64 false (.gpr 26) 24) s = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,z]
  have path := scalarStep (s := s) ⟨135,by decide⟩ (h.image e) h.running pc trivial (.stop (scalar s 135))
  rw [eq] at path
  refine ⟨_,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,rfl⟩
  change s.pc+24 = _
  rw [pc,BitVec.add_assoc];rfl

def skipPCTrace (p : Buffers) : List Event := [⟨p.entry+564,4,[(.read,frame p+160,8)]⟩,⟨p.entry+568,4,[]⟩]

theorem skipPC (e : Loaded l a) (h : Control a s)
    (pc : s.pc = (buffers a).entry+564) (zero : getLocal (buffers a) s.mem 48 = 0) :
    ∃ t, Steps (buffers a).entry (skipPCTrace (buffers a)) s t ∧
      Control a t ∧ t.pc = (buffers a).entry+584 ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar s 141
  have pcu : u.pc = p.entry+568 := by change s.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have rd : Grant s 141 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have align := e.geometry.frame_align (initial_align e)
      rw [frame_base] at align;exact align
    · rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 160 8 (by decide) (by decide))))))
  have eq : scalar u 142 = u.setPC (u.pc+16) := by
    have z : u.readReg64 (.gpr 9#5) = 0#64 := by
      change s.mem.read64 (s.sp+160) = _
      rw [h.sp];exact zero
    change (program 0).evalInst (.cbz .W64 false (.gpr 9) 16) u = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,z]
  have path := scalarStep (s := s) ⟨141,by decide⟩ (h.image e) h.running pc rd
    (scalarStep (s := u) ⟨142,by decide⟩ (h.image e) h.running pcu trivial (.stop (scalar u 142)))
  rw [eq] at path
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]
  refine ⟨u.setPC (u.pc+16),?_,⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,rfl⟩
  · simpa only [skipPCTrace,observe,h.sp] using path
  · change u.pc+16 = _
    rw [pcu,BitVec.add_assoc];rfl

end Quic.DetectLoss.Machine.ARM64
