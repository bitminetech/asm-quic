import Proofs.QuicRecvPNARM64Branch

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def comparedHigh (s : State) : State := cmpBranchResult s 22 11 .above 88
def comparedLow (s : State) : State := cmpBranchResult s 22 10 .atLeast 144

theorem compareHigh {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 76) :
    Fragment l s [plain l.actualEntry 76, plain l.actualEntry 80] [] (comparedHigh s) ∧
    (comparedHigh s).pc = addr l.actualEntry
      (if (w s 11).toNat < (w s 22).toNat then 168 else 84) ∧
    SameRegisters s (comparedHigh s) := by
  refine ⟨compareBranch ⟨19, by decide⟩ ⟨20, by decide⟩ rfl ready pc 22 11 .above 88
    (by decide +kernel) (by decide +kernel), ?_, cmpBranchKeeps _ _ _ _ _⟩
  unfold comparedHigh
  rw [cmpBranchPC pc]
  simp [Condition.test, addr, BitVec.add_assoc, apply_ite]

theorem compareLow {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 84) :
    Fragment l s [plain l.actualEntry 84, plain l.actualEntry 88] [] (comparedLow s) ∧
    (comparedLow s).pc = addr l.actualEntry
      (if (w s 10).toNat ≤ (w s 22).toNat then 232 else 92) ∧
    SameRegisters s (comparedLow s) := by
  refine ⟨compareBranch ⟨21, by decide⟩ ⟨22, by decide⟩ rfl ready pc 22 10 .atLeast 144
    (by decide +kernel) (by decide +kernel), ?_, cmpBranchKeeps _ _ _ _ _⟩
  unfold comparedLow
  rw [cmpBranchPC pc]
  simp [Condition.test, addr, BitVec.add_assoc, apply_ite]

def withNeighbor (s : State) (src : BitVec 5) (new : Word) : State :=
  (s.writeReg64 (.gpr 12) (w s src + new)).advancePC

def checkedNeighbor (s : State) : State := cmpBranchResult s 22 12 .unequal 60

private theorem regUnchanged {s : State} (src : BitVec 5) (new : Word)
    (r : BitVec 5) (other : r ≠ 12#5) :
    w (withNeighbor s src new) r = w s r := by
  simp [w, withNeighbor, State.writeReg64, State.advancePC, State.readReg64, RegFile.write, RegFile.read, other]

private theorem regTwelve (s : State) (src : BitVec 5) (new : Word) :
    w (withNeighbor s src new) 12 = w s src + new := by
  simp [w, withNeighbor, State.writeReg64, State.advancePC, State.readReg64, RegFile.write, RegFile.read]

theorem compareBelow {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 92) :
    Fragment l s [plain l.actualEntry 92, plain l.actualEntry 96, plain l.actualEntry 100] []
      (checkedNeighbor (withNeighbor s 10 (-1))) ∧
    (checkedNeighbor (withNeighbor s 10 (-1))).pc = addr l.actualEntry
      (if w s 22 ≠ w s 10 - 1 then 160 else 104) := by
  let mid := withNeighbor s 10 (-1)
  have first : Fragment l s [plain l.actualEntry 92] [] mid := by
    have step := minusOne ⟨23, by decide⟩ ready pc 12 10 (by decide +kernel)
    simpa [mid, withNeighbor, BitVec.sub_eq_add_neg] using step
  have midPC : mid.pc = addr l.actualEntry 96 := by
    exact advanceAt (show (s.writeReg64 (.gpr 12) (w s 10 + (-1))).pc = _ from pc)
  have midReady : Ready l mid := readyTransport ready rfl rfl
  refine ⟨first.append (compareBranch ⟨24, by decide⟩ ⟨25, by decide⟩ rfl midReady midPC
      22 12 .unequal 60 (by decide +kernel) (by decide +kernel)), ?_⟩
  unfold checkedNeighbor
  rw [cmpBranchPC midPC, regUnchanged _ _ _ (by decide), regTwelve]
  rw [show w s 10 + (-1 : Word) = w s 10 - 1 by bv_omega]
  simp [Condition.test, addr, BitVec.add_assoc, apply_ite]

theorem compareAbove {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 168) :
    Fragment l s [plain l.actualEntry 168, plain l.actualEntry 172, plain l.actualEntry 176] []
      (cmpBranchResult (withNeighbor s 11 1) 22 12 .unequal 12) ∧
    (cmpBranchResult (withNeighbor s 11 1) 22 12 .unequal 12).pc =
      addr l.actualEntry (if w s 22 ≠ w s 11 + 1 then 188 else 180) := by
  let mid := withNeighbor s 11 1
  have first : Fragment l s [plain l.actualEntry 168] [] mid :=
    plusOne ⟨42, by decide⟩ ready pc 12 11 (by decide +kernel)
  have midPC : mid.pc = addr l.actualEntry 172 :=
    advanceAt (show (s.writeReg64 (.gpr 12) (w s 11 + 1)).pc = _ from pc)
  have midReady : Ready l mid := readyTransport ready rfl rfl
  refine ⟨first.append (compareBranch ⟨43, by decide⟩ ⟨44, by decide⟩ rfl midReady midPC
      22 12 .unequal 12 (by decide +kernel) (by decide +kernel)), ?_⟩
  rw [cmpBranchPC midPC, regUnchanged _ _ _ (by decide), regTwelve]
  simp [Condition.test, addr, BitVec.add_assoc, apply_ite]

theorem scanNext {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 160) :
    ∃ t, Fragment l s [plain l.actualEntry 160, plain l.actualEntry 164] [] t ∧
      t.pc = addr l.actualEntry 60 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      w t 25 = w s 25 + 1 ∧
      (∀ r : BitVec 5, r ≠ 25 → w t r = w s r) := by
  let mid := (s.writeReg64 (.gpr 25) (w s 25 + 1)).advancePC
  let t := mid.setPC (addr l.actualEntry 60)
  have first := plusOne ⟨40, by decide⟩ ready pc 25 25 (by decide +kernel)
  have midPC : mid.pc = addr l.actualEntry 164 :=
    advanceAt (show (s.writeReg64 (.gpr 25) (w s 25 + 1)).pc = _ from pc)
  have midReady : Ready l mid := readyTransport ready rfl rfl
  have back := jump ⟨41, by decide⟩ midReady midPC (-104) (by decide +kernel)
  have target : mid.pc + (-104 : Word) = addr l.actualEntry 60 := by
    rw [midPC]
    simp [addr, BitVec.add_assoc]
  rw [target] at back
  refine ⟨t, first.append back, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [t, mid, w, State.writeReg64, State.advancePC, State.setPC, State.readReg64,
      RegFile.read, RegFile.write]
  · intro r away
    change r ≠ 25#5 at away
    simp [t, mid, w, State.writeReg64, State.advancePC, State.setPC, State.readReg64,
      RegFile.read, RegFile.write, away]

end Quic.RecvPN.ARM64
