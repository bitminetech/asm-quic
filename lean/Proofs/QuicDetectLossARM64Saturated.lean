import Proofs.QuicDetectLossARM64Scale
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

def saturatedTrace (p : Buffers) : List Event :=
  [⟨p.entry+128,4,[]⟩,⟨p.entry+132,4,[]⟩,⟨p.entry+160,4,[]⟩]

theorem saturated_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat) (h : Scaled a s 128) :
    ∃ t, Steps (buffers a).entry (saturatedTrace (buffers a)) s t ∧ WithCutoff a t := by
  let p := buffers a
  have image := h.toControl.image e
  let u := scalar s 32
  let v := scalar u 33
  let t := scalar v 40
  have pcu : u.pc = p.entry+132 := by change s.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry+160 := by change u.pc+28 = _;rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry+164 := by change v.pc+4 = _;rw [pcv,BitVec.add_assoc];rfl
  have path : Steps p.entry (saturatedTrace p) s t :=
    scalarStep (s := s) ⟨32,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := u) ⟨33,by decide⟩ image h.running pcu trivial
        (scalarStep (s := v) ⟨40,by decide⟩ image h.running pcv trivial (.stop t)))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 22 _).write 23 _).read j = _
    simp [RegFile.read,RegFile.write,n22,n23]
  have sat := saturated a.input valid high
  exact ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,sat.1.symm,sat.2.symm⟩

end Quic.DetectLoss.Machine.ARM64
