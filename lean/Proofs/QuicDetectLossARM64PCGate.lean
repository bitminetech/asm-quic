import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCPhase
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


variable {d : Children l} {off : Nat}

theorem pc_test (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : PCFrame a s 564) :
    ∃ t, Steps (buffers a).entry (skipPCTrace (buffers a)) s t ∧
      PCFrame a t (if span a.input.x = 0 then 584 else 572) := by
  let p := buffers a
  have isZero : spanWord a.input.x = 0 ↔ span a.input.x = 0 := by
    rw [← a.input.spanValue valid ne]
    exact ⟨fun h => by rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have pc := h.pc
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
  have pos : u.pc = p.entry+568 := pcu
  let t := u.setPC (p.entry + BitVec.ofNat 64 (if span a.input.x = 0 then 584 else 572))
  have eq : scalar u 142 = t := by
    have z : u.readReg64 (.gpr 9#5) = spanWord a.input.x := by
      change s.mem.read64 (s.sp+160) = _
      rw [h.sp];exact h.span
    change (program 0).evalInst (.cbz .W64 false (.gpr 9) 16) u = _
    by_cases zero : span a.input.x = 0
    · have test := isZero.mpr zero
      simp [Program.evalInst,execInstWithSvc,State.readReg,z,test,t,pos,zero,BitVec.add_assoc,State.setPC]
    · have test := mt isZero.mp zero
      simp [Program.evalInst,execInstWithSvc,State.readReg,z,test,t,pos,zero,BitVec.add_assoc,State.setPC,State.advancePC] <;> exact test
  have path := scalarStep (s := s) ⟨141,by decide⟩ (h.toControl.image e) h.running pc rd
    (scalarStep (s := u) ⟨142,by decide⟩ (h.toControl.image e) h.running pcu trivial (.stop (scalar u 142)))
  rw [eq] at path
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]
  have conn : reg u 19 = connection a := by
    change (s.regs.write 9 _).read 19 = _
    rw [show (s.regs.write 9 (s.mem.read64 (s.sp+160))).read 19 = s.regs.read 19 by
      simp [RegFile.read,RegFile.write]]
    exact h.connPtr
  refine ⟨t,?_,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,rfl,h.reduced,conn,h.span⟩⟩
  simpa only [skipPCTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.ARM64
