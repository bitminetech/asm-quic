import Proofs.QuicTPReadARM64LoopAt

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


theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def cmpCursor (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~reg s 22) true).2, pc := s.pc+4}

def branchCursor (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+980} else {s with pc := s.pc+4}

theorem cmpPath (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 92) :
    Path engine os.profile a.b [observe a.b.entry 23 s] s (cmpCursor s) := by
  apply wrapperAt e.geometry (size os _) ⟨23,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨23,by decide⟩ =
    .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0 from rfl]
  evaluateScalar cmpCursor
  all_goals try rfl

theorem branchPath (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 96) :
    Path engine os.profile a.b [observe a.b.entry 24 s] s (branchCursor s) := by
  apply wrapperAt e.geometry (size os _) ⟨24,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨24,by decide⟩ = .bCond .CS 980 from rfl]
  evaluateScalar branchCursor
  all_goals try rfl

def guardLog (b : Buffers) : List Event := [⟨b.entry+92,4,[]⟩,⟨b.entry+96,4,[]⟩]

theorem loopGuard {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 92 cur wire q) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((guardLog a.b).map Observation.step) s t ∧
      LoopAt a t (if wire.length = 0 then 1076 else 100) cur wire q := by
  let u := cmpCursor s
  have pc : u.pc = a.b.entry + 96 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p := (cmpPath e h.frame h.live h.pc).append (branchPath (s := u) e h.frame h.live pc)
  have scope : Scoped os.profile a.b (guardLog a.b) :=
    .cons (e.geometry.observed (d := 92) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 96) (by rw [size os];decide) (by decide) noAccess) .empty)
  have cond : ConditionHolds .CS u.pstate = decide (a.b.stop.toNat ≤ cur.toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 21) (~~~reg s 22) true).2 = _
    rw [unsignedCarry,h.cursor,h.stop]
  have high := h.mem.unread.stop
  refine ⟨branchCursor u,.block p scope,?_⟩
  unfold branchCursor
  rw [cond]
  by_cases done : wire.length = 0
  · simp only [done,if_true,show a.b.stop.toNat ≤ cur.toNat by omega,decide_true]
    refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change u.pc + 980 = _
    rw [pc,BitVec.add_assoc];rfl
  · simp only [done,if_false,show ¬ a.b.stop.toNat ≤ cur.toNat by omega,decide_false,Bool.false_eq_true]
    refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl

end Quic.TPRead.ARM64
