import Proofs.QuicStreamTellARM64RoomExecute
import Proofs.QuicStreamTellNotice
import Proofs.QuicStreamTellARM64Launch

namespace Quic.StreamTell.ARM64

open Arm64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst100
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst104 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+120),pc := s.pc+4}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 104) :
    Path engine os.profile a.b [observe a.b.entry 26 s] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨26,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨26,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 120 false from rfl]
  evaluateScalar inst104
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst108 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 108) :
    Path engine os.profile a.b [observe a.b.entry 27 s] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨27,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨27,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst108
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst268 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst268 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 268) :
    Path engine os.profile a.b [observe a.b.entry 67 s] s (inst268 s) := by
  apply wrapperAt e.geometry (size os _) ⟨67,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨67,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst268
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst272 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+120),pc := s.pc+4}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 272) :
    Path engine os.profile a.b [observe a.b.entry 68 s] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨68,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨68,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 120 false from rfl]
  evaluateScalar inst272
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst276 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 276) :
    Path engine os.profile a.b [observe a.b.entry 69 s] s (inst276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨69,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨69,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst276
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst560 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst560
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst564 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+120),pc := s.pc+4}

theorem at_inst564 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 564) :
    Path engine os.profile a.b [observe a.b.entry 141 s] s (inst564 s) := by
  apply wrapperAt e.geometry (size os _) ⟨141,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨141,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 120 false from rfl]
  evaluateScalar inst564
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst568 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst568
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst680 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst680 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 680) :
    Path engine os.profile a.b [observe a.b.entry 170 s] s (inst680 s) := by
  apply wrapperAt e.geometry (size os _) ⟨170,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨170,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst680
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst684 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+120),pc := s.pc+4}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 684) :
    Path engine os.profile a.b [observe a.b.entry 171 s] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) ⟨171,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨171,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 120 false from rfl]
  evaluateScalar inst684
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst688 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst688 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 688) :
    Path engine os.profile a.b [observe a.b.entry 172 s] s (inst688 s) := by
  apply wrapperAt e.geometry (size os _) ⟨172,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨172,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst688
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst812 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst812 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 812) :
    Path engine os.profile a.b [observe a.b.entry 203 s] s (inst812 s) := by
  apply wrapperAt e.geometry (size os _) ⟨203,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨203,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst812
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst816 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+120),pc := s.pc+4}

theorem at_inst816 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 816) :
    Path engine os.profile a.b [observe a.b.entry 204 s] s (inst816 s) := by
  apply wrapperAt e.geometry (size os _) ⟨204,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨204,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 120 false from rfl]
  evaluateScalar inst816
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst820 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 820) :
    Path engine os.profile a.b [observe a.b.entry 205 s] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) ⟨205,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨205,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst820
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.StreamTell.ARM64
