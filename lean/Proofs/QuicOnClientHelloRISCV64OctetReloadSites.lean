import Proofs.QuicOnClientHelloRISCV64OctetDecodeWord

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.OnClientHello.Registered
private abbrev cr : BitVec 3 → cregidx := .Cregidx

theorem check144 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 144).run s = .ok (.BTYPE (1268,rr 0,rr 10,.BNE)) s := by
  change (encdec_backwards 0x4e051a63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem check332 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 332).run s = .ok (.BTYPE (1080,rr 0,rr 10,.BNE)) s := by
  change (encdec_backwards 0x42051c63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem check378 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 378).run s = .ok (.BTYPE (1034,rr 0,rr 10,.BNE)) s := by
  change (encdec_backwards 0x40051563).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem check668 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 668).run s = .ok (.BTYPE (744,rr 0,rr 10,.BNE)) s := by
  change (encdec_backwards 0x2e051463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

def cursorOffset : ByteField → Nat
  | .session => 148
  | .methods => 336
  | .method => 382
  | .versions => 672

theorem reload0 (k : ByteField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cursorOffset k + 0)).run s = .ok (.C_LDSP (17,rr 10)) s := by
  have raw : (decodeAt (cursorOffset k + 0)).run s = (encdec_compressed_backwards 0x652a).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem reload2 (k : ByteField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cursorOffset k + 2)).run s = .ok (.C_ADDI (1,rr 10)) s := by
  have raw : (decodeAt (cursorOffset k + 2)).run s = (encdec_compressed_backwards 0x0505).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem reload4 (k : ByteField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cursorOffset k + 4)).run s = .ok (.C_LDSP (16,rr 11)) s := by
  have raw : (decodeAt (cursorOffset k + 4)).run s = (encdec_compressed_backwards 0x658a).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.OnClientHello.RISCV64.Octet
