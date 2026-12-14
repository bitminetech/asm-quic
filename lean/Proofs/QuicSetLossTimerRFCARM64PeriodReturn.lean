import Expected.QuicSetLossTimerRFCARM64PeriodReturn
import Proofs.QuicSetLossTimerRFCARM64LossStep

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem pcOffset (base : Word) (k n : Nat) :
    addr base k + BitVec.ofNat 64 (4 * n) = addr base (k + n) := by
  simp [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem returnSegment (base : Word) (k : Nat) (s : State) (limit : k + 3 < words.length)
    (branch : decode words[k] = some (.cbz .W64 true .x0 12))
    (load : decode words[k+1] = some (.ldr .W64 .X64 false .x0 (.Offset .sp 56)))
    (jump : decode words[k+2] = some (.b 8))
    (sentinel : decode words[k+3] = some (.moveWide .W64 .MOVN .x0 0 0))
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base k) (aligned : s.spAligned = true)
    (readable : ptr s 0 = 0 → s.mem.canRead (s.sp + 56) 8 = true) :
    Retired (program base) s
      ((addr base k, [], []) ::
        if ptr s 0 = 0 then
          [(addr base (k+1), [(s.sp+56, 8)], []), (addr base (k+2), [], [])]
        else [(addr base (k+3), [], [])])
      ((s.writeReg64 .x0 (selectedPeriod s)).setPC (addr base (k+4))) := by
  have pcNext (i : Nat) : addr base i + 4 = addr base (i + 1) := pcOffset base i 1
  have pcJump : addr base (k + 2) + 8 = addr base (k + 4) := by
    simpa [Nat.add_assoc] using pcOffset base (k + 2) 2
  have pcTaken : addr base k + 12 = addr base (k + 3) := pcOffset base k 3
  by_cases zero : ptr s 0 = 0
  · simp only [zero, if_true, selectedPeriod]
    let t := s.setPC (addr base (k+1))
    let u := (s.writeReg64 .x0 (s.mem.read64 (s.sp+56))).setPC (addr base (k+2))
    refine fetchedAt ⟨k, by omega⟩ image running pc branch
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := t) ?_ ?_
    · have x0 : s.readReg64 .x0 = 0 := zero
      simp [Program.evalInst, execInstWithSvc, State.readReg, x0, State.advancePC, State.setPC, t, pc]
      exact pcNext k
    refine fetchedAt ⟨k+1, by omega⟩ image running rfl load rfl (t := u) ?_ ?_
    · change (if !s.spAligned then _ else _) = _
      rw [aligned]
      change (if !(s.mem.canRead (s.sp+56) 8) then _ else _) = _
      rw [readable zero]
      change ((s.setPC (addr base (k + 1))).writeReg64 .x0
        (s.mem.read64 (s.sp + 56))).advancePC = u
      simp [u, State.setPC, State.writeReg64, State.advancePC]
      exact pcNext (k + 1)
    refine fetchedAt ⟨k+2, by omega⟩ image running rfl jump rfl ?_ (.done _)
    simp [Program.evalInst, execInstWithSvc, u, State.setPC, State.writeReg64]
    exact pcJump
  · simp only [zero, if_false, selectedPeriod]
    let t := s.setPC (addr base (k+3))
    refine fetchedAt ⟨k, by omega⟩ image running pc branch
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, pc]) (t := t) ?_ ?_
    · have x0 : s.readReg64 .x0 ≠ 0#64 := zero
      simp [Program.evalInst, execInstWithSvc, State.readReg, t, pc, State.setPC]
      rw [if_neg x0]
      exact congrArg s.setPC pcTaken
    refine fetchedAt ⟨k+3, by omega⟩ image running rfl sentinel rfl ?_ (.done _)
    simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, State.writeReg64,
      t, unset, State.writeReg]
    exact pcNext (k + 3)

theorem period_return_equal : PeriodReturnExpected := by
  intro path base s image running pc aligned readable
  cases path <;>
    apply returnSegment base _ s (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) image running pc aligned readable

end Quic.SetLossTimer.RFC9002.ARM64
