import Proofs.QuicStreamTellARM64Produce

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

def inst652 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst652 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 652)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 163 s] s (inst652 s) := by
  apply wrapperAt e.geometry (size os _) ⟨163,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨163,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst652
  all_goals try rfl

def inst656 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8448,pc := s.pc+4}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 656) :
    Path engine os.profile a.b [observe a.b.entry 164 s] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) ⟨164,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨164,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 10) 8448 0 from rfl]
  evaluateScalar inst656
  all_goals try rfl

def inst660 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| reg s 10),pc := s.pc+4}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 660) :
    Path engine os.profile a.b [observe a.b.entry 165 s] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) ⟨165,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨165,by decide⟩ = .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst660
  all_goals try rfl

def inst664 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 664)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 166 s] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) ⟨166,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨166,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst664
  all_goals try rfl

def inst772 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+56)),pc := s.pc+4}

theorem at_inst772 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 772)
    (access : s.mem.canRead (reg s 20+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 193 s] s (inst772 s) := by
  apply wrapperAt e.geometry (size os _) ⟨193,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨193,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 56) from rfl]
  change s.mem.canRead (s.regs.read 20+56) 8 = true at access
  simp at access
  evaluateScalar inst772
  all_goals try rfl

def inst776 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 21+24) (reg s 9),pc := s.pc+4}

theorem at_inst776 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 776)
    (access : s.mem.canWrite (reg s 21+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 194 s] s (inst776 s) := by
  apply wrapperAt e.geometry (size os _) ⟨194,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨194,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 21) 24) from rfl]
  change s.mem.canWrite (s.regs.read 21+24) 8 = true at access
  simp at access
  evaluateScalar inst776
  all_goals try rfl

def inst780 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst780 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 780)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 195 s] s (inst780 s) := by
  apply wrapperAt e.geometry (size os _) ⟨195,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨195,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst780
  all_goals try rfl

def inst784 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551607),pc := s.pc+4}

theorem at_inst784 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 784) :
    Path engine os.profile a.b [observe a.b.entry 196 s] s (inst784 s) := by
  apply wrapperAt e.geometry (size os _) ⟨196,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨196,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551607 from rfl]
  evaluateScalar inst784
  all_goals try rfl

def inst788 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 16384),pc := s.pc+4}

theorem at_inst788 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 788) :
    Path engine os.profile a.b [observe a.b.entry 197 s] s (inst788 s) := by
  apply wrapperAt e.geometry (size os _) ⟨197,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨197,by decide⟩ = .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 16384 from rfl]
  evaluateScalar inst788
  all_goals try rfl

def inst792 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 792)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 198 s] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) ⟨198,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨198,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst792
  all_goals try rfl

def inst904 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+112)),pc := s.pc+4}

theorem at_inst904 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 904)
    (access : s.mem.canRead (reg s 20+112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 226 s] s (inst904 s) := by
  apply wrapperAt e.geometry (size os _) ⟨226,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨226,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 112) from rfl]
  change s.mem.canRead (s.regs.read 20+112) 8 = true at access
  simp at access
  evaluateScalar inst904
  all_goals try rfl

def inst908 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+344)),pc := s.pc+4}

theorem at_inst908 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 908)
    (access : s.mem.canRead (reg s 20+344) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 227 s] s (inst908 s) := by
  apply wrapperAt e.geometry (size os _) ⟨227,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨227,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 344) from rfl]
  change s.mem.canRead (s.regs.read 20+344) 8 = true at access
  simp at access
  evaluateScalar inst908
  all_goals try rfl

def inst912 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 9-reg s 10),pc := s.pc+4}

theorem at_inst912 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 912) :
    Path engine os.profile a.b [observe a.b.entry 228 s] s (inst912 s) := by
  apply wrapperAt e.geometry (size os _) ⟨228,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨228,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst912
  congr 1
  simp only [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,BitVec.add_assoc]
  ac_rfl

def inst916 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 21+24) (reg s 10),pc := s.pc+4}

theorem at_inst916 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 916)
    (access : s.mem.canWrite (reg s 21+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 229 s] s (inst916 s) := by
  apply wrapperAt e.geometry (size os _) ⟨229,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨229,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 21) 24) from rfl]
  change s.mem.canWrite (s.regs.read 21+24) 8 = true at access
  simp at access
  evaluateScalar inst916
  all_goals try rfl

def inst920 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+344) (reg s 9),pc := s.pc+4}

theorem at_inst920 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 920)
    (access : s.mem.canWrite (reg s 20+344) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 230 s] s (inst920 s) := by
  apply wrapperAt e.geometry (size os _) ⟨230,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨230,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 344) from rfl]
  change s.mem.canWrite (s.regs.read 20+344) 8 = true at access
  simp at access
  evaluateScalar inst920
  all_goals try rfl

end Quic.StreamTell.ARM64
