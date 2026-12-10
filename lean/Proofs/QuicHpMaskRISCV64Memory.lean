import Expected.QuicHpMaskRISCV64Memory
import Proofs.QuicHpMaskRISCV64

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

theorem one_fallthrough : FallthroughExpected := by
  intro base site s t member live effect atNext
  obtain ⟨atPC, misa, landingPads, fetched⟩ := live
  have dc := decoded s (zca_enabled s misa) landingPads site member
  have getPC : (get_arch_pc ()).run s =
      .ok (base + BitVec.ofNat 64 site.offset) s := run_read _ _ _ atPC
  have pcNext : base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width =
      fallthrough base site := by
    simp [fallthrough, BitVec.ofNat_add, BitVec.add_assoc]
  have retired : (retireDecoded execute site.encoding.width site.instr).run s =
      .ok true (put t .PC (fallthrough base site)) := by
    change (execute site.instr).run (put s .nextPC (fallthrough base site)) = _ at effect
    simp only [retireDecoded, run_bind, getPC, pcNext, run_next_pc,
      effect, run_tick _ _ atNext, run_pure]
  exact Replay.step member atPC fetched dc retired (Replay.done _)

theorem load_effect : LoadEffectExpected := by
  intro s src dst imm word t read written
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false word = word from BitVec.signExtend_eq word, written]
  rfl

theorem store_effect : StoreEffectExpected := by
  intro s src dst imm word t read written
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, written]
  rfl

theorem Replay.append {base : Address} {s t u : RAMMachine} {n m : Nat}
    (head : Replay base s n t) (tail : Replay base t m u) : Replay base s (n + m) u := by
  induction head with
  | done => simpa using tail
  | step member pc fetched decoded retired rest ih =>
    simpa only [Nat.add_right_comm] using Replay.step member pc fetched decoded retired (ih tail)

end Quic.HpMask.RISCV64
