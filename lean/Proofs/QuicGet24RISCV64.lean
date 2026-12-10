import Models.QuicGet24RISCV64
import LeanRV64D.Fetch
import Proofs.RISCV64WordRAM
noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
abbrev Machine := SequentialState RegisterType trivialChoiceSource
private abbrev r : BitVec 5 → regidx := .Regidx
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
theorem decode_load0 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00054283).run m = .ok (.LOAD (0, r 10, r 5, true, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_load1 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00154303).run m = .ok (.LOAD (1, r 10, r 6, true, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_load2 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00254383).run m = .ok (.LOAD (2, r 10, r 7, true, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_or1 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0062e2b3).run m = .ok (.RTYPE (r 6, r 5, r 5, .OR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_or2 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0072e2b3).run m = .ok (.RTYPE (r 7, r 5, r 5, .OR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0055b023).run m = .ok (.STORE (0, r 5, r 11, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift16 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x02c2).run m = .ok (.C_SLLI (16, r 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0322).run m = .ok (.C_SLLI (8, r 6)) m := by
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

private theorem run_read (m : Machine) (reg : Register) (value : RegisterType reg)
    (h : m.regs.get? reg = some value) :
    (LeanRV64D.readReg reg).run m = .ok value m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem execute_load0 (s : Machine) (data : BitVec 8)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (0 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 5) true 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x5 (data.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  rfl

theorem execute_load1 (s : Machine) (data : BitVec 8)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (1 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 1 (r 10) (r 6) true 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x6 (data.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  rfl

theorem execute_load2 (s : Machine) (data : BitVec 8)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (2 : BitVec 12)) 1
      (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 2 (r 10) (r 7) true 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x7 (data.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  rfl

theorem execute_shift16 (s : Machine) (v : BitVec 64) (known : s.regs.get? .x5 = some v) :
    (execute_SHIFTIOP 16 (r 5) (r 5) .SLLI).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x5 (v <<< 16)) := by
  have read : (rX_bits (r 5)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem expand_shift16 : execute_C_SLLI 16 (r 5) =
    .ExecuteAs (.SHIFTIOP (16, r 5, r 5, .SLLI)) := rfl

theorem execute_shift8 (s : Machine) (v : BitVec 64) (known : s.regs.get? .x6 = some v) :
    (execute_SHIFTIOP 8 (r 6) (r 6) .SLLI).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x6 (v <<< 8)) := by
  have read : (rX_bits (r 6)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem expand_shift8 : execute_C_SLLI 8 (r 6) =
    .ExecuteAs (.SHIFTIOP (8, r 6, r 6, .SLLI)) := rfl

theorem execute_or6 (s : Machine) (a b : BitVec 64)
    (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x6 = some b) :
    (execute_RTYPE (r 6) (r 5) (r 5) .OR).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x5 (a ||| b)) := by
  have ra : (rX_bits (r 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a ha]
  have rb : (rX_bits (r 6)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 b hb]
  simp only [execute_RTYPE, run_bind, ra, rb, run_pure]
  rfl

theorem execute_or7 (s : Machine) (a b : BitVec 64)
    (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x7 = some b) :
    (execute_RTYPE (r 7) (r 5) (r 5) .OR).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.put s .x5 (a ||| b)) := by
  have ra : (rX_bits (r 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a ha]
  have rb : (rX_bits (r 7)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 b hb]
  simp only [execute_RTYPE, run_bind, ra, rb, run_pure]
  rfl

theorem execute_store64 (s t : Machine) (data : BitVec 64)
    (read : (rX_bits (r 5)).run s = .ok data s)
    (write : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 5) (r 11) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
theorem store64_mapped (s : Machine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some address)
    (source : s.regs.get? .x5 = some data) :
    (execute_STORE 0 (r 5) (r 11) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 11)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address pointer]
  have rd : (rX_bits (r 5)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 11#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access

end Quic.Get24.RISCV64
