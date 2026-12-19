import Proofs.QuicTPReadARM64Init

namespace Quic.TPRead.ARM64

open Arm64
open Quic.Baseline Quic.TPRead.Registered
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

def exit0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 8, pc := s.pc+4}

theorem atExit0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1204) :
    Path engine os.profile a.b [observe a.b.entry 301 s] s (exit0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨301,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨301,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 8 0 from rfl]
  evaluateScalar exit0
  all_goals try rfl

def exit1 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem atExit1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1208)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+80) 8 = true)
    (hi : s.mem.canRead (s.sp+80+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 302 s] s (exit1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨302,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨302,by decide⟩ = .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar exit1
  all_goals try rfl

def exit2 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem atExit2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1212)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+64) 8 = true)
    (hi : s.mem.canRead (s.sp+64+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 303 s] s (exit2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨303,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨303,by decide⟩ = .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar exit2
  all_goals try rfl

def exit3 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem atExit3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1216)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+48) 8 = true)
    (hi : s.mem.canRead (s.sp+48+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 304 s] s (exit3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨304,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨304,by decide⟩ = .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar exit3
  all_goals try rfl

def exit4 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem atExit4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1220)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+32) 8 = true)
    (hi : s.mem.canRead (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 305 s] s (exit4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨305,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨305,by decide⟩ = .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar exit4
  all_goals try rfl

def exit5 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem atExit5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1224)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+16) 8 = true)
    (hi : s.mem.canRead (s.sp+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 306 s] s (exit5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨306,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨306,by decide⟩ = .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar exit5
  all_goals try rfl

def exit6 (s : Arm64.State) : Arm64.State :=
  {s with sp := s.sp+256, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem atExit6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1228)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp) 8 = true)
    (hi : s.mem.canRead (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 307 s] s (exit6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨307,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨307,by decide⟩ = .ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 256) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar exit6
  all_goals try rfl

def exit7 (s : Arm64.State) : Arm64.State :=
  {s with pc := reg s 30}

theorem atExit7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1232) :
    Path engine os.profile a.b [observe a.b.entry 308 s] s (exit7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨308,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨308,by decide⟩ = .ret (.gpr 30) from rfl]
  evaluateScalar exit7
  all_goals try rfl

end Quic.TPRead.ARM64
