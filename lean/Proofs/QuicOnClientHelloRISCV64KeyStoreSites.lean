import Proofs.QuicOnClientHelloRISCV64InnerOffers

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst1030 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1030).run s = .ok (.C_MV (rr 5,rr 11)) s := by
  change (encdec_compressed_backwards 0x82ae).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1032 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1032).run s = .ok (.C_MV (rr 11,rr 23)) s := by
  change (encdec_compressed_backwards 0x85de).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1034 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1034).run s = .ok (.C_SDSP (18,rr 5)) s := by
  change (encdec_compressed_backwards 0xe916).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.OnClientHello.RISCV64
