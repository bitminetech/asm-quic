import Proofs.QuicTPReadARM64Guard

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

def initialTest (s : Arm64.State) : Arm64.State :=
  if ((reg s 23).setWidth 32).getLsbD 15 then {s with pc := s.pc+4} else {s with pc := s.pc+128}

theorem initialPath (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1076) :
    Path engine os.profile a.b [observe a.b.entry 269 s] s (initialTest s) := by
  apply wrapperAt e.geometry (size os _) ⟨269,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨269,by decide⟩ = .tbz .W32 false (.gpr 23) 15 128 from rfl]
  evaluateScalar initialTest
  all_goals split <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  all_goals try rfl

def initialLog (b : Buffers) : List Event := [⟨b.entry+1076,4,[]⟩]

theorem initialGuard {cur : Address} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1076 cur [] q) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((initialLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 15 ∈ q.seen then 1080 else 1204) cur [] q := by
  have scope : Scoped os.profile a.b (initialLog a.b) :=
    .cons (e.geometry.observed (d := 1076) (by rw [size os];decide) (by decide) noAccess) .empty
  refine ⟨_,.block (initialPath e h.frame h.live h.pc) scope,?_⟩
  have cond : ((reg s 23).setWidth 32).getLsbD 15 = decide (15 ∈ q.seen) := by
    rw [h.seen,BitVec.getLsbD_setWidth,mask_lookup _ _ (by decide)]
    simp
  unfold initialTest
  rw [cond]
  by_cases ok : 15 ∈ q.seen <;> simp only [ok,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change s.pc + 128 = _
    rw [h.pc,BitVec.add_assoc];rfl

end Quic.TPRead.ARM64
