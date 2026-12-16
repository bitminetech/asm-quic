import Proofs.QuicDetectLossScanRead
import Proofs.QuicDetectLossARM64SeedRun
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

def sizeTrace (p : Buffers) (c : Address) : List Event :=
  [⟨p.entry+180,4,[(.read,c+2216,8)]⟩,⟨p.entry+184,4,[]⟩]

theorem size_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : Initialized a s 180) :
    ∃ t, Steps (buffers a).entry (sizeTrace (buffers a) (connection a)) s t ∧
      Initialized a t (if a.input.x.occupied = [] then 540 else 188) := by
  let p := buffers a
  let u := scalar s 45
  have image := h.toControl.image e
  have f : Field p (connection a+2216) (a.input.c+2216) :=
    a.input.connField 2216 (by decide) (by decide)
  have rd : Grant s 45 := by
    change s.mem.canRead (reg s 19+2216) 8 = true
    rw [h.connPtr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have pcu : u.pc = p.entry+184 := by change s.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨45,by decide⟩ image h.running h.pc rd
      (scalarStep (s := u) ⟨46,by decide⟩ image h.running pcu trivial (.stop (scalar u 46)))
  have run : Steps p.entry (sizeTrace p (connection a)) s (scalar u 46) := by
    simpa only [sizeTrace,observe,h.connPtr] using path
  have num : reg u 9 = 0 ↔ a.input.x.occupied = [] := by
    change s.mem.read64 (reg s 19+2216) = 0 ↔ _
    rw [h.connPtr,prior_word h.view e f]
    exact empty_test a.input valid
  have branch : scalar u 46 =
      if a.input.x.occupied = [] then u.setPC (u.pc+356) else u.advancePC := by
    have z : u.readReg64 (.gpr 9#5) = 0#64 ↔ a.input.x.occupied = [] := num
    change (program 0).evalInst (.cbz .W64 false (.gpr 9) 356) u = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,z]
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]
  rw [branch] at run
  by_cases zero : a.input.x.occupied = []
  · rw [if_pos zero] at run ⊢
    refine ⟨_,run,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,h.cutoff,h.latest,h.cursor,h.seeds⟩
    change u.pc+356 = _
    rw [pcu,BitVec.add_assoc];rfl
  · rw [if_neg zero] at run ⊢
    refine ⟨_,run,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,h.cutoff,h.latest,h.cursor,h.seeds⟩
    change u.pc+4 = _
    rw [pcu,BitVec.add_assoc];rfl

end Quic.DetectLoss.Machine.ARM64
