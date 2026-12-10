import Expected.QuicHpMaskRISCV64Link
import Proofs.QuicHpMaskRISCV64

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem callMember : callSite ∈ sites := by
  exact List.getElem_mem (l := sites) (n := 32) (by decide)

private theorem callTarget (slide : Address) :
    slide + Profile.wrapper .linuxRiscv64 + 72#64 + (46360#21).signExtend 64 =
      slide + Profile.ctr .linuxRiscv64 := by
  simp [Profile.wrapper, Profile.ctr, BitVec.add_assoc]

theorem linked_call : LinkedCallExpected := by
  intro slide s atPC misa landingPads fetched aligned
  let base := slide + Profile.wrapper .linuxRiscv64
  let pc := base + 72#64
  let resume := base + 76#64
  let target := slide + Profile.ctr .linuxRiscv64
  let staged := put s .nextPC resume
  let jumped := put (put staged .nextPC target) .x1 resume
  have redir : pc + sign_extend (m := 64) (46360#21) = target := callTarget slide
  have compressed := zca_enabled s misa
  have dc := decoded s compressed landingPads callSite callMember
  have stepPC : staged.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have next := read_put s .nextPC resume
  have permit := permit_jump staged target aligned (zca_after_nextPC s resume misa)
  have result : (execute callSite.instr).run staged = .ok (.Retire_Success ()) jumped := by
    simp only [callSite, execute, expand, executeScalar, execute_JAL, get_next_pc, run_bind,
      run_read staged .nextPC resume next, run_read staged .PC pc stepPC]
    erw [redir, permit]
    rfl
  have nextTarget : jumped.regs.get? .nextPC = some target :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have retired : (retireDecoded execute callSite.encoding.width callSite.instr).run s =
      .ok true (put jumped .PC target) := by
    have getPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ atPC
    have fall : pc + BitVec.ofNat 64 callSite.encoding.width = resume := by
      simp [pc, resume, callSite, Encoding.width, BitVec.add_assoc]
    simp only [retireDecoded, run_bind, getPC, fall, run_next_pc, ← show staged = put s .nextPC resume from rfl,
      result, run_tick _ _ nextTarget, run_pure]
  have same : put jumped .PC target = linkedState slide s := rfl
  rw [same] at retired
  exact Replay.step callMember atPC fetched dc retired (Replay.done _)

end Quic.HpMask.RISCV64
