import Proofs.QuicTPReadARM64TokenGuard
import Proofs.QuicTPReadTokenStore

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

def tokenMove0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21+0)),pc := s.pc+4}

theorem tokenMoveStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 864) (lo : s.mem.canRead (reg s 21+0) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 216 s] s (tokenMove0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨216,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨216,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 0) from rfl]
  change s.mem.canRead (s.regs.read 21#5+0#64) 8 = true at lo
  simp only [BitVec.add_zero] at lo
  evaluateScalar tokenMove0
  all_goals try rfl

def tokenMove1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 21+8)),pc := s.pc+4}

theorem tokenMoveStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 868) (lo : s.mem.canRead (reg s 21+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 217 s] s (tokenMove1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨217,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨217,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 8) from rfl]
  change s.mem.canRead (s.regs.read 21#5+8#64) 8 = true at lo
  evaluateScalar tokenMove1
  all_goals try rfl

def tokenMove2 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+232) (reg s 9)).write64 (s.sp+232+8) (reg s 10),pc := s.pc+4}

theorem tokenMoveStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 872)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+232) 8 = true)
    (hi : s.mem.canWrite (s.sp+232+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 218 s] s (tokenMove2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨218,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨218,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 232) from rfl]
  simp at lo
  simp at hi
  evaluateScalar tokenMove2
  all_goals try rfl

def tokenMove3 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+192}

theorem tokenMoveStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 876) :
    Path engine os.profile a.b [observe a.b.entry 219 s] s (tokenMove3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨219,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨219,by decide⟩ = .b 192 from rfl]
  evaluateScalar tokenMove3
  all_goals try rfl

end Quic.TPRead.ARM64
