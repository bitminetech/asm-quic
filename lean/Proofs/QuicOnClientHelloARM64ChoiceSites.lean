import Proofs.QuicOnClientHelloARM64Parse

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst1868 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 0 then {s with pc := s.pc+4} else {s with pc := s.pc+120}

theorem at_inst1868 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1868) :
    Path engine os.profile a.b [observe a.b.entry 467 s] s (inst1868 s) := by
  apply wrapperAt e.geometry (size os _) ⟨467,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨467,by decide⟩ = .tbz .W32 false (.gpr 23) 0 120 from rfl]
  evaluateScalar inst1868
  all_goals first | rfl | (split <;> simp_all)

def inst1872 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 1 then {s with pc := s.pc+4} else {s with pc := s.pc+124}

theorem at_inst1872 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1872) :
    Path engine os.profile a.b [observe a.b.entry 468 s] s (inst1872 s) := by
  apply wrapperAt e.geometry (size os _) ⟨468,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨468,by decide⟩ = .tbz .W32 false (.gpr 23) 1 124 from rfl]
  evaluateScalar inst1872
  all_goals first | rfl | (split <;> simp_all)

def inst1876 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 2 then {s with pc := s.pc+4} else {s with pc := s.pc+120}

theorem at_inst1876 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1876) :
    Path engine os.profile a.b [observe a.b.entry 469 s] s (inst1876 s) := by
  apply wrapperAt e.geometry (size os _) ⟨469,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨469,by decide⟩ = .tbz .W32 false (.gpr 23) 2 120 from rfl]
  evaluateScalar inst1876
  all_goals first | rfl | (split <;> simp_all)

def inst1880 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 3 then {s with pc := s.pc+4} else {s with pc := s.pc+124}

theorem at_inst1880 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1880) :
    Path engine os.profile a.b [observe a.b.entry 470 s] s (inst1880 s) := by
  apply wrapperAt e.geometry (size os _) ⟨470,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨470,by decide⟩ = .tbz .W32 false (.gpr 23) 3 124 from rfl]
  evaluateScalar inst1880
  all_goals first | rfl | (split <;> simp_all)

def inst1884 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 4 then {s with pc := s.pc+4} else {s with pc := s.pc+136}

theorem at_inst1884 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1884) :
    Path engine os.profile a.b [observe a.b.entry 471 s] s (inst1884 s) := by
  apply wrapperAt e.geometry (size os _) ⟨471,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨471,by decide⟩ = .tbz .W32 false (.gpr 23) 4 136 from rfl]
  evaluateScalar inst1884
  all_goals first | rfl | (split <;> simp_all)

def inst1932 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 5 then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem at_inst1932 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1932) :
    Path engine os.profile a.b [observe a.b.entry 483 s] s (inst1932 s) := by
  apply wrapperAt e.geometry (size os _) ⟨483,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨483,by decide⟩ = .tbz .W32 true (.gpr 23) 5 12 from rfl]
  evaluateScalar inst1932
  all_goals first | rfl | (split <;> simp_all)

def inst1940 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 6 then {s with pc := s.pc+4} else {s with pc := s.pc+56}

theorem at_inst1940 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1940) :
    Path engine os.profile a.b [observe a.b.entry 485 s] s (inst1940 s) := by
  apply wrapperAt e.geometry (size os _) ⟨485,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨485,by decide⟩ = .tbz .W32 false (.gpr 23) 6 56 from rfl]
  evaluateScalar inst1940
  all_goals first | rfl | (split <;> simp_all)

def inst1888 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 7 then {s with pc := s.pc+4} else {s with pc := s.pc+28}

theorem at_inst1888 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1888) :
    Path engine os.profile a.b [observe a.b.entry 472 s] s (inst1888 s) := by
  apply wrapperAt e.geometry (size os _) ⟨472,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨472,by decide⟩ = .tbz .W32 false (.gpr 23) 7 28 from rfl]
  evaluateScalar inst1888
  all_goals first | rfl | (split <;> simp_all)

end Quic.OnClientHello.ARM64
