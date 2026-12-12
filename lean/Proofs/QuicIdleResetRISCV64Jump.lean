import Expected.QuicIdleResetRISCV64Jump
import Proofs.QuicIdleResetRISCV64Branch

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem executeJump (s : RAMMachine) (pc fall : Word) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) (link : Bool) :
    (execute_JAL imm (r (if link then 1 else 0))).run s =
      .ok (.Retire_Success ()) (let t := put s .nextPC (pc + imm.signExtend 64)
                               if link then put t .x1 fall else t) := by
  have edge := permit_jump s (pc + imm.signExtend 64) aligned compressed
  cases link <;>
    simp only [Bool.false_eq_true, if_false, if_true, execute_JAL, get_next_pc, run_bind, run_pure,
      run_read s .PC pc atPC, run_read s .nextPC fall atNext,
      show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, edge]
  all_goals rfl

theorem jump_equal : JumpExpected := by
  intro c e s frame j word imm link catalog pc dest aligned
  let fall := address c.base (4 * j + 4)
  let z := staged c s j
  let q := put z .nextPC dest
  let t := if link then put q .x1 fall else q
  have zFrame : Frame c z := frameReg frame .nextPC fall (by simp [preserved,ScratchRegister])
  have qFrame : Frame c q := frameReg zFrame .nextPC dest (by simp [preserved,ScratchRegister])
  have tFrame : Frame c t := by
    cases link
    · exact qFrame
    · exact frameReg qFrame .x1 fall (by simp [preserved])
  have atPC : z.regs.get? .PC = some (address c.base (4 * j)) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have atNext : z.regs.get? .nextPC = some fall := read_put _ _ _
  have next : t.regs.get? .nextPC = some dest := by
    have nq : q.regs.get? .nextPC = some dest := read_put _ _ _
    cases link
    · exact nq
    · exact (read_put_other _ _ _ _ (by decide)).trans nq
  have ins := executeJump z _ fall imm atPC atNext aligned (e.cpu z zFrame).1 link
  have obs : observe s (.JAL (imm,r (if link then 1 else 0))) =
      some (address c.base (4 * j),none,none) := by simp [observe,pc]
  have cpu := e.cpu s frame
  exact ⟨fetched_word c.mapping s t c.base j _ dest _ catalog pc (codeEven c e j)
    (e.fetch s frame j _ catalog) cpu.1 cpu.2 obs ins next,
    frameReg tFrame .PC dest (by simp [preserved,ScratchRegister])⟩

end Quic.IdleReset.RISCV64
