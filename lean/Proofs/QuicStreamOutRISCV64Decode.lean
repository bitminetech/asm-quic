import Expected.QuicStreamOutRISCV64Program
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.StreamOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

private abbrev r : BitVec 5 → regidx := .Regidx

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private abbrev cr : BitVec 3 → cregidx := .Cregidx

def mulLow : mul_op := ⟨.Low, .Signed, .Signed⟩

private theorem decodedMulOp (s : RAMMachine) :
    (encdec_mul_op_backwards 0).run s = .ok mulLow s := rfl


def supported (op : instruction) : Bool :=
  match Quic.HeapFree.RISCV64.expand (expand op) with
  | .UTYPE .. | .LOAD .. | .STORE .. | .ITYPE .. | .RTYPE .. | .SHIFTIOP ..
  | .BTYPE .. | .JAL .. | .JALR .. | .MUL .. => true
  | _ => false

theorem decode_7131 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7131).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e006 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe006).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e422 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe422).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e826 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe826).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ec4a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xec4a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f04e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf04e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f452 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf452).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f856 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf856).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fc5a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xfc5a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e0de (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe0de).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e4e2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe4e2).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e8e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe8e6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ecea (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xecea).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f0ee (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf0ee).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8caa (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8caa).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8ab2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8ab2).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8d3a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8d3a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01058c13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01058c13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0005b283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0005b283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_005c8933 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x005c8933).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6584 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6584).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_94e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x94e6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0205b983 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0205b983).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_99b6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x99b6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8dce (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8dce).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0185ba03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0185ba03).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_9a4e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x9a4e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_419902b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x419902b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f896 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf896).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_3a0c8513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x3a0c8513).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_188c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x188c).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_18b0 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x18b0).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_bc2f20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xbc2f20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7be6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7be6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_42a1 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x42a1).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fc96 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xfc96).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_03093283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x03093283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_2002f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x2002f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0c028163 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0c028163).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_413a0333 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x413a0333).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_43e5 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x43e5).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0a736c63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0a736c63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4285 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4285).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f116 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf116).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8526 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8526).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_028a8593 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x028a8593).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8662 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8662).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1114 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1114).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1138 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1138).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_b62ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xb62ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_752a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x752a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_cd59 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xcd59).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4291 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4291).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00598023 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00598023).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0985 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0985).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02093283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02093283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1888 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1888).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_18ac (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x18ac).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0110 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0110).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_bc6f20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xbc6f20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_658a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x658a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0130 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0130).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00064683 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00064683).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00d98023 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00d98023).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0605 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0605).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_15fd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x15fd).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f9ed (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf9ed).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_04093283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x04093283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ba2f20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xba2f20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_06893283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x06893283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_b7ef20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xb7ef20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_dff2f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xdff2f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02593823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02593823).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_429d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x429d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e916 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe916).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ed5e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xed5e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0908 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0908).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_85ca (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x85ca).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00850613 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00850613).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_86d6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x86d6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_3da000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x3da000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_028a8513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x028a8513).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_b52ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xb52ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4002f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x4002f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08028f63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08028f63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_43c5 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x43c5).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08736a63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08736a63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a98ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xa98ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_cd2d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xcd2d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4295 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4295).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_afcf20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xafcf20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ad8f20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xad8f20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_bff2f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xbff2f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_334000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x334000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_aacff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xaacff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8316 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8316).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6f85 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6f85).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01f37333 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01f37333).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0a030563 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0a030563).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1002f313 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x1002f313).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08031963 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08031963).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08736c63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08736c63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_9e6ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x9e6ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_cd3d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xcd3d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_42c5 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x42c5).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a4af20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xa4af20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_15093283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x15093283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a26f20ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xa26f20ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_28e000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x28e000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a06ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xa06ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7ffd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7ffd).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1ffd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1ffd).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01f2f2b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01f2f2b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4f85 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4f85).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0fae (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0fae).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_14029e63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x14029e63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08093283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08093283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0ff2f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0ff2f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_04028063 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x04028063).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08893303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08893303).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_09093383 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x09093383).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_40638633 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x40638633).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_851a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x851a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4581 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4581).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4b01 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4b01).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a0c9 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xa0c9).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_12050c63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x12050c63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_932a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x932a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08693423 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08693423).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fc7367e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfc7367e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08090513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08090513).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4591 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4591).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f882 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf882).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fcae (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xfcae).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_cc1fb0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xcc1fb0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_bf6d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xbf6d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0802f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0802f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02028363 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02028363).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_06893303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x06893303).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_06093383 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x06093383).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00736d63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00736d63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_851e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x851e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4585 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4585).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4601 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4601).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4b05 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4b05).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a8a5 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xa8a5).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f7f2f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xf7f2f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_07893e03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x07893e03).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_406e0eb3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x406e0eb3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_006e7363 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x006e7363).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4e81 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4e81).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00cef363 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00cef363).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8676 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8676).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7ff48f93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x7ff48f93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_041fbe03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x041fbe03).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_049fbf03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x049fbf03).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_41ee0eb3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x41ee0eb3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01ee7363 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01ee7363).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0102fe13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0102fe13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_000e0c63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x000e0c63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0202fe13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0202fe13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_000e1863 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x000e1863).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00c30e33 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00c30e33).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_407e0e33 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x407e0e33).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_001e3593 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x001e3593).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e191 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe191).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ce3d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xce3d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4b09 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4b09).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f8aa (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf8aa).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e132 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe132).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e55e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe55e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_419482b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x419482b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_000c3283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x000c3283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ed16 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xed16).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_413a02b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x413a02b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0079f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0079f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f516 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf516).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8566 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8566).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1890 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1890).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ff89f713 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xff89f713).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_191c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x191c).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_194000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x194000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e139 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe139).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_75ea (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x75ea).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_c1a9 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xc1a9).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_99ae (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x99ae).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_754a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x754a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f00b02e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xf00b02e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f45b04e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xf45b04e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_75e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x75e6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_660a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x660a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_06693423 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x06693423).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_049fb383 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x049fb383).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_93aa (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x93aa).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_047fb4a3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x047fb4a3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00c56963 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00c56963).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_c599 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xc599).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0202e293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0202e293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_41b982b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x41b982b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_005d3023 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x005d3023).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4501 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4501).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6082 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6082).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6422 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6422).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_64c2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x64c2).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6962 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6962).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7982 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7982).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7a22 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7a22).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7ac2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7ac2).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7b62 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7b62).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6b86 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6b86).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6c26 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6c26).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6cc6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6cc6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6d66 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6d66).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7d86 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7d86).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_6129 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6129).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8082 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8082).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

end Quic.StreamOut.RISCV64
