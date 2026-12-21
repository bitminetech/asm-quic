import Expected.QuicOnAckRISCV64Program
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.OnAck.RISCV64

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

theorem decode_6184 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x6184).run s = .ok op s ∧ supported op = true := by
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

theorem decode_0085b903 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0085b903).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_89b2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x89b2).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0105ba03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0105ba03).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0185ba83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0185ba83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4b81 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4b81).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_280a0f63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x280a0f63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0484b283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0484b283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00040337 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00040337).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0062f2b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0062f2b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e916 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe916).run s = .ok op s ∧ supported op = true := by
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

theorem decode_f92e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf92e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1908 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1908).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_192c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x192c).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ab4ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xab4ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_756a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x756a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_9526 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x9526).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_8c2a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x8c2a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0089b283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0089b283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_010c3303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x010c3303).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_53fd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x53fd).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02731263 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02731263).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4385 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4385).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02791163 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02791163).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0104b383 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0104b383).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00039d63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00039d63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0484b383 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0484b383).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0083f393 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0083f393).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00039763 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00039763).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_008beb93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x008beb93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a019 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xa019).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00537463 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00537463).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_005c3823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x005c3823).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7ff48f93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x7ff48f93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_091fb283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x091fb283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_06028e63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x06028e63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_099fb303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x099fb303).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_031e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x031e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_929a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x929a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_92e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x92e6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0102b303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0102b303).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0002b283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0002b283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_06030063 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x06030063).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0102b383 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0102b383).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0033fe13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0033fe13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_052e1763 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x052e1763).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0002be03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0002be03).run s = .ok op s ∧ supported op = true := by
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

theorem decode_054ef263 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x054ef263).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_004e9f13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x004e9f13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_9f4e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x9f4e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_000f3f83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x000f3f83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0e85 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0e85).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fffe68e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfffe68e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_008f3f83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x008f3f83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ffcfe4e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xffcfe4e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00c3fe93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00c3fe93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4f21 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4f21).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01ee9d63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01ee9d63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_001beb93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x001beb93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0089be83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0089be83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01de1763 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01de1763).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_004beb93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x004beb93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0082be83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0082be83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f8f6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf8f6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0043e393 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0043e393).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0072b823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0072b823).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02e1 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x02e1).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_137d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x137d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_b74d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xb74d).run s = .ok op s ∧ supported op = true := by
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

theorem decode_0a9fb283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0a9fb283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0a5b7763 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0a5b7763).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_855a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x855a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f12a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf12a).run s = .ok op s ∧ supported op = true := by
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

theorem decode_110c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x110c).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_1130 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x1130).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_929ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x929ff0ef).run s = .ok op s ∧ supported op = true := by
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

theorem decode_9566 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x9566).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0b05 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0b05).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01053283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01053283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01000337 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01000337).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0062f333 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0062f333).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fc030ae3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfc030ae3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0102d313 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0102d313).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0ff37313 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0ff37313).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fd2314e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfd2314e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00053303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00053303).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4381 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4381).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fb43ffe3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfb43ffe3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00439e13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00439e13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_9e4e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x9e4e).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_000e3e83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x000e3e83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_008e3f03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x008e3f03).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0385 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0385).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_ffd366e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xffd366e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fe6f64e3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfe6f64e3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0182de13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0182de13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_002e7e13 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x002e7e13).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_000e0463 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x000e0463).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_002beb93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x002beb93).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_01d31763 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x01d31763).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00853e83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00853e83).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_04000337 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x04000337).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00030863 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00030863).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_08000337 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x08000337).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0062e2b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0062e2b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00553823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00553823).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_419482b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x419482b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_41950533 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x41950533).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f116 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf116).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f52a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf52a).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4305 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4305).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_f91a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xf91a).run s = .ok op s ∧ supported op = true := by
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

theorem decode_a0fff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xa0fff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_b7b1 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xb7b1).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_100b8463 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x100b8463).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_006bf293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x006bf293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4319 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4319).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02629a63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02629a63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0d0cb283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0d0cb283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_537d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x537d).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02628563 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02628563).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_7346 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x7346).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0262e263 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0262e263).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_406282b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x406282b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e116 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe116).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4281 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4281).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4389 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4389).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00791363 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00791363).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_82d6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x82d6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e516 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe516).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_010c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x010c).run s = .ok op s ∧ supported op = true := by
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

theorem decode_0d0c8693 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0d0c8693).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0ee000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0ee000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_001bf293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x001bf293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0a028e63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0a028e63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fc96 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xfc96).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_e14a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xe14a).run s = .ok op s ∧ supported op = true := by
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

theorem decode_196000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x196000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_045b7b63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x045b7b63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_81bff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x81bff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0062f3b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0062f3b3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fc038ae3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfc038ae3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fff34313 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xfff34313).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00653823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00653823).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_650c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x650c).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_63c1 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x63c1).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_13fd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x13fd).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0072f633 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0072f633).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_fcae (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xfcae).run s = .ok op s ∧ supported op = true := by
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

theorem decode_7ff48513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x7ff48513).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0b950513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0b950513).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0110 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0110).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0914 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x0914).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_348000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x348000ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_b755 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0xb755).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_091fb583 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x091fb583).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_099f8513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x099f8513).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_95e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x95e6).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_a35ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0xa35ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0104b283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0104b283).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_02029563 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x02029563).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0082f293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0082f293).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00029f63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00029f63).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_4585 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    ∃ op, (encdec_compressed_backwards 0x4585).run s = .ok op s ∧ supported op = true := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_854ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x854ff0ef).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_00628663 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x00628663).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0e0fbca3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0e0fbca3).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_0d0c8593 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x0d0c8593).run s = .ok op s ∧ supported op = true := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  exact ⟨_,rfl,rfl⟩

theorem decode_3c4000ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ op, (encdec_backwards 0x3c4000ef).run s = .ok op s ∧ supported op = true := by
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

end Quic.OnAck.RISCV64
