import Proofs.QuicDiscardSpaceARM64Point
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



def testTrace (p : Buffers) (v : Address) : List Event :=
  [⟨p.entry + 64,4,[(.read,v,8)]⟩,⟨p.entry + 68,4,[]⟩,⟨p.entry + 72,4,[]⟩]

theorem test_run (e : Loaded l a) (h : Pointed a s 64) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a) (pn a)) s t ∧
      Pointed a t (if repeated a then 188 else 76) := by
  let p := buffers a
  have rd := prior_word h.view e (flag_field a)

  let u := scalar s 16
  let v : State := {u with pc := u.pc+4,pstate := (scalar u 17).pstate}
  have ea : reg u 9 = flags a := by
    change s.mem.read64 (reg s 21) = _
    rw [h.ptr];exact rd
  have grant : Grant s 16 := by
    change s.mem.canRead (reg s 21) 8 = true
    rw [h.ptr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl ((flag_field a).area e.geometry)))
  have pc1 : u.pc = p.entry + 68 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pc2 : v.pc = p.entry + 72 := by
    change u.pc + 4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨16,by decide⟩ (h.image e) h.running h.pc grant
    (scalarStep (s := u) ⟨17,by decide⟩ (h.image e) h.running pc1 trivial
      (scalarStep (s := v) ⟨18,by decide⟩ (h.image e) h.running pc2 trivial (.stop _)))
  have z : v.pstate.z = (reg u 9 &&& 4 == 0) := by
    change ((program 0).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 4) u).pstate.z = _
    simp [Program.evalInst,execInstWithSvc,evalLogical,State.readReg,State.writeReg,
      State.readReg64,State.setPState,State.setPC,State.advancePC,reg,HeapFree.ARM64.reg]
  have bit : (!v.pstate.z) = repeated a := by rw [z,ea,← flag_mask];rfl
  have c : Control a v := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 (s.mem.read64 (reg s 21))).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9]
  have path' : Steps p.entry (testTrace p (pn a)) s (scalar v 18) := by
    simpa only [testTrace,observe,h.ptr] using path
  have step : scalar v 18 = (if repeated a then v.setPC (v.pc+116) else v.advancePC) := by
    rw [← bit];rfl
  rw [step] at path'
  cases b : repeated a <;> rw [b] at path' <;>
    refine ⟨_,path',⟨c.running,c.sp,c.fixed,c.saved,c.writes⟩,?_,h.base,h.request,h.connPtr,h.view,h.ptr,h.success⟩
  · change v.pc + 4 = p.entry + 76
    rw [pc2,BitVec.add_assoc];rfl
  · change v.pc + 116 = p.entry + 188
    rw [pc2,BitVec.add_assoc];rfl

end Quic.DiscardSpace.Machine.ARM64
