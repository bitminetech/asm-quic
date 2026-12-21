import Proofs.QuicStreamTellARM64ConnExecute
import Proofs.QuicStreamTellHandles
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

def inst176 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 176) :
    Path engine os.profile a.b [observe a.b.entry 44 s] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨44,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨44,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst176
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst180
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst184 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 21+16),pc := s.pc+4}

theorem at_inst184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 184) :
    Path engine os.profile a.b [observe a.b.entry 46 s] s (inst184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨46,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨46,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 16 false from rfl]
  evaluateScalar inst184
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst192 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 192) :
    Path engine os.profile a.b [observe a.b.entry 48 s] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨48,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨48,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst192
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst196 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 19),pc := s.pc+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 196) :
    Path engine os.profile a.b [observe a.b.entry 49 s] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨49,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨49,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst196
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst200 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 21+24),pc := s.pc+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 200) :
    Path engine os.profile a.b [observe a.b.entry 50 s] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨50,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨50,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 24 false from rfl]
  evaluateScalar inst200
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst368
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst372
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst376 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 25+16),pc := s.pc+4}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 25) 16 false from rfl]
  evaluateScalar inst376
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst636 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst636
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst640 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 640) :
    Path engine os.profile a.b [observe a.b.entry 160 s] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) ⟨160,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨160,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst640
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst644 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 21+16),pc := s.pc+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 644) :
    Path engine os.profile a.b [observe a.b.entry 161 s] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) ⟨161,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨161,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 16 false from rfl]
  evaluateScalar inst644
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst756 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst756
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst760 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst760 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 760) :
    Path engine os.profile a.b [observe a.b.entry 190 s] s (inst760 s) := by
  apply wrapperAt e.geometry (size os _) ⟨190,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨190,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst760
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst764 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 21+16),pc := s.pc+4}

theorem at_inst764 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 764) :
    Path engine os.profile a.b [observe a.b.entry 191 s] s (inst764 s) := by
  apply wrapperAt e.geometry (size os _) ⟨191,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨191,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 16 false from rfl]
  evaluateScalar inst764
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst888 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst888 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 888) :
    Path engine os.profile a.b [observe a.b.entry 222 s] s (inst888 s) := by
  apply wrapperAt e.geometry (size os _) ⟨222,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨222,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst888
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst892 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst892 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 892) :
    Path engine os.profile a.b [observe a.b.entry 223 s] s (inst892 s) := by
  apply wrapperAt e.geometry (size os _) ⟨223,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨223,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst892
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst896 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 21+16),pc := s.pc+4}

theorem at_inst896 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 896) :
    Path engine os.profile a.b [observe a.b.entry 224 s] s (inst896 s) := by
  apply wrapperAt e.geometry (size os _) ⟨224,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨224,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 21) 16 false from rfl]
  evaluateScalar inst896
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamTell.ARM64
