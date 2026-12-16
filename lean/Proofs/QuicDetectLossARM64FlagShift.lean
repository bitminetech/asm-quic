import Proofs.QuicDetectLossPacketFlags
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64LiveSlot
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


variable {i off : Nat} {item : Expected.Slot}

def flagShiftTrace (p : Buffers) : List Event := [⟨p.entry+364,4,[]⟩]

theorem flagShift_run (e : Loaded l a) (h : Visiting a s i item 364)
    (info : reg s 9 = infoW a.input item) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (flagShiftTrace (buffers a)) s t ∧
      Visiting a t i item 368 ∧ reg t 12 = flagsW a.input item ∧
      reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  let t : State := {s with regs := s.regs.write 12 (reg s 9 >>> (24 : Nat)),pc := s.pc+4}
  have shift : scalar s 91 = t := by
    change (program 0).evalInst (.bitfield .W64 .UBFM (.gpr 12) (.gpr 9) 24 63) s = _
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [Program.evalInst,execInstWithSvc,evalBitfield,eq,State.readReg,State.writeReg,
      t,reg,HeapFree.ARM64.reg,State.setPC,State.writeReg64,State.advancePC]
  have path : Steps p.entry (flagShiftTrace p) s t := by
    rw [← shift]
    exact scalarStep (s := s) ⟨91,by decide⟩ (h.toControl.image e) h.running h.pc trivial (.stop _)
  have pct : t.pc = p.entry + 368 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n12 : j ≠ 12#5 := fun hj => (by decide : ¬18 ≤ (12#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 12 _).read j = _
    simp [RegFile.read,RegFile.write,n12]

  refine ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
    h.remaining,
    h.record⟩,?_,time⟩
  exact congrArg (fun x : Address => x >>> (24 : Nat)) info

end Quic.DetectLoss.Machine.ARM64
