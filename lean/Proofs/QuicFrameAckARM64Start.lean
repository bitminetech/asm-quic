import Proofs.QuicFrameAckARM64Fetch
import Proofs.QuicFrameAckScope

namespace Quic.FrameAck.ARM64
open Quic.Baseline
open Arm64
open Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 19200
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,Arm64.State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setMem,Arm64.State.advancePC,Arm64.State.setPC,reg,Arm64.State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def opa9b27bfd (s : Arm64.State) : Arm64.State :=
  {s with sp := s.sp- 224, mem := (s.mem.write64 (s.sp- 224) (reg s 29)).write64 (s.sp- 224+8) (reg s 30), pc := s.pc+4}

theorem opa9b27bfd_eq (pr : Program) (s : Arm64.State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp- 224) 8 = true)
    (h2 : s.mem.canWrite (s.sp- 224+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (- 224))) s = opa9b27bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9b27bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl


def firstEvent (b : Buffers) : Event := ⟨b.entry,4,[(.write,b.sp - 224,16)]⟩

theorem first {p : Profile} {b : Buffers} {s : Arm64.State}
    (g : Geometry p b) (sz : (b.code p).size = 664) (frameSize : frame p = 224)
    (image : HasImage b.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = b.entry) (sp : s.sp = b.sp) (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp- 224) 8 = true) (hi : s.mem.canWrite (s.sp- 224+8) 8 = true) :
    Path engine p b [firstEvent b] s (opa9b27bfd s) ∧ permitted p b (firstEvent b) ∧
    (opa9b27bfd s).sp = b.fp p + 0 ∧ (opa9b27bfd s).pc = b.entry + 4 := by
  have step := opa9b27bfd_eq (program b.entry) s al lo hi
  have inst : instruction ⟨0,by decide⟩ =
      .stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (- 224)) := by rfl
  rw [← inst] at step
  have path := wrapperAt g sz ⟨0,by decide⟩ image live (by simp [pc]) step (.nil _)
  have eq : observe b.entry 0 s = firstEvent b := by simp [observe,firstEvent,sp]
  change Path engine p b [observe b.entry 0 s] s (opa9b27bfd s) at path
  rw [eq] at path
  refine ⟨path,?_,by simp [opa9b27bfd,sp,Buffers.fp,frameSize] <;> bv_omega,by simp [opa9b27bfd,pc]⟩
  have ok : writes p b (b.sp - 224) 16 := by
    have address : b.sp - 224 = b.fp p + BitVec.ofNat 64 0 := by rw [Buffers.fp,frameSize]; bv_omega
    rw [address]
    exact .inr (.inr (.inr ((g.frameWord (by rw [frameSize]; decide) (by decide)))))
  have h := g.observed (d := 0) (w := 4) (by rw [sz]; decide) (by decide)
    (singleAccess (x := (.write,b.sp - 224,16)) ok)
  simpa [firstEvent] using h

end Quic.FrameAck.ARM64
