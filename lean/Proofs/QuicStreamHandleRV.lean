import Expected.QuicStreamHandleRV
import Proofs.RISCV64StableRAM

noncomputable section

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000

theorem wrapper_bytes :
    Linked.image .linuxRV =
      words.flatMap fun word => (List.range 4).map fun i =>
        UInt8.ofBitVec (word.extractLsb' (8 * i) 8) := by
  decide +kernel

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem decode_linked : DecodeExpected := by
  intro s i landing
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    change (encdec_backwards words[i.val]!).run s = .ok (instruction i.val) s
    rw [h]
    unfold encdec_backwards
    simp (config := {decide := true}) only [words, instruction, List.getElem!_cons_zero,
      List.getElem!_cons_succ, ↓run_bind, ↓run_pure, decode_register, pause_enabled, landing, ↓reduceIte]
    rfl

end Quic.StreamHandle.RISCV64
