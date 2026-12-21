import Proofs.QuicPacketBuildRISCV64MoveUtil

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

inductive MoveSite where
  | long | source | token | short

def MoveSite.off : MoveSite → Nat
  | .long => 144
  | .source => 176
  | .token => 316
  | .short => 372

theorem move0 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (j.off+0)).run s = .ok (.C_BEQZ (9,.Cregidx 4)) s := by
  rw [show (decodeAt (j.off+0)).run s = (encdec_compressed_backwards 0xca09).run s by cases j <;> rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem move2 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (j.off+2)).run s = .ok (.LOAD (0,rr 11,rr 13,true,1)) s := by
  rw [show (decodeAt (j.off+2)).run s = (encdec_backwards 0x0005c683).run s by cases j <;> rfl]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem move6 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (j.off+6)).run s = .ok (.STORE (0,rr 13,rr 10,1)) s := by
  rw [show (decodeAt (j.off+6)).run s = (encdec_backwards 0x00d50023).run s by cases j <;> rfl]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem move10 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (j.off+10)).run s = .ok (.C_ADDI (1,rr 11)) s := by
  rw [show (decodeAt (j.off+10)).run s = (encdec_compressed_backwards 0x0585).run s by cases j <;> rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem move12 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (j.off+12)).run s = .ok (.C_ADDI (1,rr 10)) s := by
  rw [show (decodeAt (j.off+12)).run s = (encdec_compressed_backwards 0x0505).run s by cases j <;> rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem move14 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (j.off+14)).run s = .ok (.C_ADDI (-1,rr 12)) s := by
  rw [show (decodeAt (j.off+14)).run s = (encdec_compressed_backwards 0x167d).run s by cases j <;> rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem move16 (j : MoveSite) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (j.off+16)).run s = .ok (.C_BNEZ (-7,.Cregidx 4)) s := by
  rw [show (decodeAt (j.off+16)).run s = (encdec_compressed_backwards 0xfa6d).run s by cases j <;> rfl]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.PacketBuild.RISCV64
