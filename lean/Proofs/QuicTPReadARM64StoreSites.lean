import Proofs.QuicTPReadARM64FindLimit

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def writeOp0 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+160) (reg s 1),pc := s.pc+4}

theorem writeOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+160) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (writeOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 160) from rfl]
  simp at lo
  evaluateScalar writeOp0
  all_goals try rfl

def writeOp1 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+504}

theorem writeOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 564) :
    Path engine os.profile a.b [observe a.b.entry 141 s] s (writeOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨141,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨141,by decide⟩ = .b 504 from rfl]
  evaluateScalar writeOp1
  all_goals try rfl

def writeOp2 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+168) (reg s 1),pc := s.pc+4}

theorem writeOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (writeOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 168) from rfl]
  simp at lo
  evaluateScalar writeOp2
  all_goals try rfl

def writeOp3 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+480}

theorem writeOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (writeOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .b 480 from rfl]
  evaluateScalar writeOp3
  all_goals try rfl

def writeOp4 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+176) (reg s 1),pc := s.pc+4}

theorem writeOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 600) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+176) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 150 s] s (writeOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨150,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨150,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 176) from rfl]
  simp at lo
  evaluateScalar writeOp4
  all_goals try rfl

def writeOp5 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+464}

theorem writeOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 604) :
    Path engine os.profile a.b [observe a.b.entry 151 s] s (writeOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨151,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨151,by decide⟩ = .b 464 from rfl]
  evaluateScalar writeOp5
  all_goals try rfl

def writeOp6 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+184) (reg s 1),pc := s.pc+4}

theorem writeOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 616) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+184) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 154 s] s (writeOp6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨154,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨154,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 184) from rfl]
  simp at lo
  evaluateScalar writeOp6
  all_goals try rfl

def writeOp7 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+448}

theorem writeOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 620) :
    Path engine os.profile a.b [observe a.b.entry 155 s] s (writeOp7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨155,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨155,by decide⟩ = .b 448 from rfl]
  evaluateScalar writeOp7
  all_goals try rfl

def writeOp8 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+192) (reg s 1),pc := s.pc+4}

theorem writeOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+192) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (writeOp8 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 192) from rfl]
  simp at lo
  evaluateScalar writeOp8
  all_goals try rfl

def writeOp9 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+432}

theorem writeOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (writeOp9 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .b 432 from rfl]
  evaluateScalar writeOp9
  all_goals try rfl

def writeOp10 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+200) (reg s 1),pc := s.pc+4}

theorem writeOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 660) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+200) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 165 s] s (writeOp10 s) := by
  apply wrapperAt e.geometry (size os _) ⟨165,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨165,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 200) from rfl]
  simp at lo
  evaluateScalar writeOp10
  all_goals try rfl

def writeOp11 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+404}

theorem writeOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 664) :
    Path engine os.profile a.b [observe a.b.entry 166 s] s (writeOp11 s) := by
  apply wrapperAt e.geometry (size os _) ⟨166,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨166,by decide⟩ = .b 404 from rfl]
  evaluateScalar writeOp11
  all_goals try rfl

def writeOp12 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+208) (reg s 1),pc := s.pc+4}

theorem writeOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 708) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+208) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 177 s] s (writeOp12 s) := by
  apply wrapperAt e.geometry (size os _) ⟨177,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨177,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 208) from rfl]
  simp at lo
  evaluateScalar writeOp12
  all_goals try rfl

def writeOp13 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+356}

theorem writeOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 712) :
    Path engine os.profile a.b [observe a.b.entry 178 s] s (writeOp13 s) := by
  apply wrapperAt e.geometry (size os _) ⟨178,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨178,by decide⟩ = .b 356 from rfl]
  evaluateScalar writeOp13
  all_goals try rfl

def writeOp14 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+216) (reg s 1),pc := s.pc+4}

theorem writeOpStep14 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 740) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 185 s] s (writeOp14 s) := by
  apply wrapperAt e.geometry (size os _) ⟨185,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨185,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 216) from rfl]
  simp at lo
  evaluateScalar writeOp14
  all_goals try rfl

def writeOp15 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+324}

theorem writeOpStep15 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 744) :
    Path engine os.profile a.b [observe a.b.entry 186 s] s (writeOp15 s) := by
  apply wrapperAt e.geometry (size os _) ⟨186,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨186,by decide⟩ = .b 324 from rfl]
  evaluateScalar writeOp15
  all_goals try rfl

def writeOp16 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+224) (reg s 1),pc := s.pc+4}

theorem writeOpStep16 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 764) (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+224) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 191 s] s (writeOp16 s) := by
  apply wrapperAt e.geometry (size os _) ⟨191,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨191,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 224) from rfl]
  simp at lo
  evaluateScalar writeOp16
  all_goals try rfl

def writeOp17 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+300}

theorem writeOpStep17 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 768) :
    Path engine os.profile a.b [observe a.b.entry 192 s] s (writeOp17 s) := by
  apply wrapperAt e.geometry (size os _) ⟨192,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨192,by decide⟩ = .b 300 from rfl]
  evaluateScalar writeOp17
  all_goals try rfl

end Quic.TPRead.ARM64
