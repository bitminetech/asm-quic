import Expected.QuicHpMaskARM64ReturnReplay
import Proofs.QuicHpMaskARM64Return
import Std.Tactic.BVDecide

namespace Quic.HpMask.ARM64
open Arm64

private def returnPrefix (s : State) (i : Nat) : State :=
  (restoreInstructions.take i).foldl (fun t instr => execInstWithSvc noSyscalls instr t) s

private theorem add_with_carry_clear (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem prefix_fields (s : State) (ready : RestoreReady s) (i : Fin 8) :
    (returnPrefix s i.val).mem = s.mem ∧ (returnPrefix s i.val).status = s.status ∧
    (returnPrefix s i.val).pc = s.pc + BitVec.ofNat 64 (4 * i.val) := by
  obtain ⟨aligned, extent, read⟩ := ready
  simp only [State.spAligned] at aligned
  have addAligned : (s.sp + 96#64) &&& 15#64 = 0#64 := by
    generalize s.sp = sp at aligned ⊢
    bv_decide
  have r0 : s.mem.canRead (s.sp + 96#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 0 (by decide)
  have r1 : s.mem.canRead (s.sp + 104#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 1 (by decide)
  have r2 : s.mem.canRead (s.sp + 112#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 2 (by decide)
  have r3 : s.mem.canRead (s.sp + 120#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 3 (by decide)
  have r4 : s.mem.canRead (s.sp + 128#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 4 (by decide)
  have r5 : s.mem.canRead (s.sp + 136#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 5 (by decide)
  have r6 : s.mem.canRead (s.sp + 144#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 6 (by decide)
  have r7 : s.mem.canRead (s.sp + 152#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 7 (by decide)
  have r8 : s.mem.canRead (s.sp + 160#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 8 (by decide)
  have r9 : s.mem.canRead (s.sp + 168#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 9 (by decide)
  have r10 : s.mem.canRead (s.sp + 176#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 10 (by decide)
  have r11 : s.mem.canRead (s.sp + 184#64) 8 = true := by
    simpa [BitVec.add_assoc] using read 11 (by decide)
  have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by
    have := i.isLt
    omega
  rcases values with h | h | h | h | h | h | h | h <;>
    simp [h, returnPrefix, restoreInstructions, execInstWithSvc, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, evalAddrMode,
      checkAddrSPAligned, MemWidth.bytes, RegFile.read, RegFile.write, checkRegSPAligned,
      AddrMode.baseReg, State.spAligned, evalAddSub, execAddSubImm, Memory.readSized,
      add_with_carry_clear, addAligned, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, BitVec.add_assoc]

private theorem next_prefix (s : State) (i : Fin 8) :
    returnPrefix s (i.val + 1) =
      execInstWithSvc noSyscalls (restoreInstructions[i.val]'(show i.val < restoreInstructions.length from i.isLt))
        (returnPrefix s i.val) := by
  have h : i.val < restoreInstructions.length := i.isLt
  rw [returnPrefix, List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

private theorem fetchByWord (profile : Profile) (base : Address) (m : Memory) (pc : Address)
    (aligned : pc.toNat % 4 = 0) (executable : m.canExec pc 4 = true) :
    (program profile base).fetchMem m pc = Arm64.decode (m.read32 pc) := by
  simp [program, Program.fetchMem, Program.ofWords, Program.externAt?, Program.hookAtOff?,
    aligned, executable]

theorem restore_replay : RestoreReplayExpected := by
  intro profile base s running ready loaded
  have fetched (i : Fin 8) :
      Step (program profile base) (returnPrefix s i.val) (returnPrefix s (i.val + 1)) := by
    obtain ⟨mem, status, pc⟩ := prefix_fields s ready i
    obtain ⟨aligned, executable, word⟩ := loaded i
    have correspondence :=
      congrArg (fun xs : List (Option Instr) => xs[i.val]?) (restore_decode profile)
    dsimp only at correspondence
    have bound : i.val < ((words profile).drop 31).length := by cases profile <;> exact i.isLt
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem bound,
      List.getElem?_eq_getElem (show i.val < restoreInstructions.length from i.isLt)] at correspondence
    have decoded := Option.some.inj correspondence
    rw [next_prefix]
    have nonSvc : (program profile base).evalInst restoreInstructions[i.val] (returnPrefix s i.val) =
        execInstWithSvc noSyscalls restoreInstructions[i.val] (returnPrefix s i.val) := by
      have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by
        have := i.isLt
        omega
      rcases values with h | h | h | h | h | h | h | h <;> simp [h, restoreInstructions] <;> rfl
    have stepover : Step (program profile base) (returnPrefix s i.val)
        ((program profile base).evalInst restoreInstructions[i.val] (returnPrefix s i.val)) := by
      apply Step.exec (inst := restoreInstructions[i.val]) (by rw [status]; exact running)
      rw [mem, pc]
      rw [fetchByWord _ _ _ _ aligned executable, word]
      exact decoded
    exact nonSvc ▸ stepover
  change Steps _ (returnPrefix s 0) (returnPrefix s 8)
  exact Steps.step (fetched 0) (Steps.step (fetched 1) (Steps.step (fetched 2)
    (Steps.step (fetched 3) (Steps.step (fetched 4) (Steps.step (fetched 5)
    (Steps.step (fetched 6) (Steps.step (fetched 7) (Steps.refl _))))))))

end Quic.HpMask.ARM64
