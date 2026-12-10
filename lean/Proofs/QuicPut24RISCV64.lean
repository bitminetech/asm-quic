import LeanRV64D.InstsEnd
import LeanRV64D.Fetch

noncomputable section
namespace Quic.Put24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl
private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl
private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift16 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01065293).run m = .ok (.SHIFTIOP (16, r 12, r 5, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift8 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00865293).run m = .ok (.SHIFTIOP (8, r 12, r 5, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store0 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00558023).run m = .ok (.STORE (0, r 5, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store1 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x005580a3).run m = .ok (.STORE (1, r 5, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store2 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00c58123).run m = .ok (.STORE (2, r 12, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_load (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6110).run m = .ok (.C_LD (0, c 2, c 4)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_zero (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4501).run m = .ok (.C_LI (0, r 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_return (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (r 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

def put (s : Machine) (r : Register) (v : RegisterType r) : Machine :=
  { s with regs := s.regs.insert r v }

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem shift16 (s : Machine) (v : BitVec 64) (known : s.regs.get? .x12 = some v) :
    (execute_SHIFTIOP 16 (r 12) (r 5) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (v >>> 16)) := by
  have read : (rX_bits (r 12)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem shift8 (s : Machine) (v : BitVec 64) (known : s.regs.get? .x12 = some v) :
    (execute_SHIFTIOP 8 (r 12) (r 5) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (v >>> 8)) := by
  have read : (rX_bits (r 12)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem expand_load : execute_C_LD 0 (c 2) (c 4) =
    .ExecuteAs (.LOAD (0, r 10, r 12, false, 8)) := rfl

theorem expand_zero : execute_C_LI 0 (r 10) =
    .ExecuteAs (.ITYPE (0, r 0, r 10, .ADDI)) := rfl

theorem expand_return : execute_C_JR (r 1) =
    .ExecuteAs (.JALR (0, r 1, r 0)) := rfl

theorem zero_status (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0) := rfl

theorem store_byte (s t : Machine) (imm : BitVec 12) (src : BitVec 5)
    (data : BitVec 64)
    (read : (rX_bits (r src)).run s = .ok data s)
    (write : (vmem_write (r 11) (sign_extend (m := 64) imm) 1
      (data.truncate 8) (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm (r src) (r 11) 1).run s = .ok (.Retire_Success ()) t := by
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      data.truncate 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read]
  erw [low, write]
  rfl

theorem load_word (s : Machine) (data : BitVec 64)
    (read : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 data) := by
  have assertWidth : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, assertWidth, imm]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false data = data from BitVec.signExtend_eq data]
  rfl

end Quic.Put24.RISCV64
