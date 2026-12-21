import Proofs.QuicPacketBuildARM64Byte

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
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

inductive MoveSite where
  | long | token | short

def MoveSite.off : MoveSite → Nat
  | .long => 176
  | .token => 352
  | .short => 420

def move0 (s : Arm64.State) : Arm64.State :=
  if reg s 2 = 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_move0 (j : MoveSite) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (j.off+0)) :
    Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+0),4,[]⟩] s (move0 s) := by
  let idx : Fin words.length := ⟨(j.off+0)/4,by cases j <;> decide⟩
  have site : 4 * idx.val = j.off+0 := by cases j <;> rfl
  have trace : observe a.b.entry idx.val s =
      ⟨a.b.entry+BitVec.ofNat 64 (j.off+0),4,[]⟩ := by cases j <;> rfl
  rw [← trace]
  apply wrapperAt e.geometry (size os _) idx (Framed.text e f).wrapper live (by rw [site];exact pc) _ (.nil _)
  rw [show instruction idx = .cbz .W64 false (.gpr 2) 20 by
    cases j
    · change instruction ⟨44,by decide⟩ = _;rfl
    · change instruction ⟨88,by decide⟩ = _;rfl
    · change instruction ⟨105,by decide⟩ = _;rfl]
  evaluateScalar move0
  all_goals try rfl

def move4 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64),pc := s.pc+4}

theorem at_move4 (j : MoveSite) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (j.off+4))
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+4),4,[(.read,reg s 1,1)]⟩] s (move4 s) := by
  let idx : Fin words.length := ⟨(j.off+4)/4,by cases j <;> decide⟩
  have site : 4 * idx.val = j.off+4 := by cases j <;> rfl
  have trace : observe a.b.entry idx.val s =
      ⟨a.b.entry+BitVec.ofNat 64 (j.off+4),4,[(.read,reg s 1,1)]⟩ := by cases j <;> rfl
  rw [← trace]
  apply wrapperAt e.geometry (size os _) idx (Framed.text e f).wrapper live (by rw [site];exact pc) _ (.nil _)
  rw [show instruction idx = .ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1) by
    cases j
    · change instruction ⟨45,by decide⟩ = _;rfl
    · change instruction ⟨89,by decide⟩ = _;rfl
    · change instruction ⟨106,by decide⟩ = _;rfl]
  change s.mem.canRead (s.regs.read 1#5) 1 = true at access
  evaluateScalar move4
  all_goals try rfl

def move8 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8),pc := s.pc+4}

theorem at_move8 (j : MoveSite) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (j.off+8))
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+8),4,[(.write,reg s 0,1)]⟩] s (move8 s) := by
  let idx : Fin words.length := ⟨(j.off+8)/4,by cases j <;> decide⟩
  have site : 4 * idx.val = j.off+8 := by cases j <;> rfl
  have trace : observe a.b.entry idx.val s =
      ⟨a.b.entry+BitVec.ofNat 64 (j.off+8),4,[(.write,reg s 0,1)]⟩ := by cases j <;> rfl
  rw [← trace]
  apply wrapperAt e.geometry (size os _) idx (Framed.text e f).wrapper live (by rw [site];exact pc) _ (.nil _)
  rw [show instruction idx = .str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1) by
    cases j
    · change instruction ⟨46,by decide⟩ = _;rfl
    · change instruction ⟨90,by decide⟩ = _;rfl
    · change instruction ⟨107,by decide⟩ = _;rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar move8
  all_goals try rfl

def move12 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 2-1),pstate := (AddWithCarry64 (reg s 2) (~~~(1#64)) true).2,pc := s.pc+4}

theorem at_move12 (j : MoveSite) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (j.off+12)) :
    Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+12),4,[]⟩] s (move12 s) := by
  let idx : Fin words.length := ⟨(j.off+12)/4,by cases j <;> decide⟩
  have site : 4 * idx.val = j.off+12 := by cases j <;> rfl
  have trace : observe a.b.entry idx.val s =
      ⟨a.b.entry+BitVec.ofNat 64 (j.off+12),4,[]⟩ := by cases j <;> rfl
  rw [← trace]
  apply wrapperAt e.geometry (size os _) idx (Framed.text e f).wrapper live (by rw [site];exact pc) _ (.nil _)
  rw [show instruction idx = .addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false by
    cases j
    · change instruction ⟨47,by decide⟩ = _;rfl
    · change instruction ⟨91,by decide⟩ = _;rfl
    · change instruction ⟨108,by decide⟩ = _;rfl]
  evaluateScalar move12
  try rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + _)]
  all_goals try rfl

def move16 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_move16 (j : MoveSite) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (j.off+16)) :
    Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+16),4,[]⟩] s (move16 s) := by
  let idx : Fin words.length := ⟨(j.off+16)/4,by cases j <;> decide⟩
  have site : 4 * idx.val = j.off+16 := by cases j <;> rfl
  have trace : observe a.b.entry idx.val s =
      ⟨a.b.entry+BitVec.ofNat 64 (j.off+16),4,[]⟩ := by cases j <;> rfl
  rw [← trace]
  apply wrapperAt e.geometry (size os _) idx (Framed.text e f).wrapper live (by rw [site];exact pc) _ (.nil _)
  rw [show instruction idx = .bCond .NE (-12) by
    cases j
    · change instruction ⟨48,by decide⟩ = _;rfl
    · change instruction ⟨92,by decide⟩ = _;rfl
    · change instruction ⟨109,by decide⟩ = _;rfl]
  evaluateScalar move16
  all_goals try rfl

end Quic.PacketBuild.ARM64
