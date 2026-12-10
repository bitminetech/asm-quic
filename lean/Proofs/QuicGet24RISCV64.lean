import Models.QuicGet24RISCV64
import Reference.QuicGet24
import LeanRV64D.Fetch
import Proofs.RISCV64WordRAM
import Proofs.RISCV64LinuxRAM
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


open Quic.RISCV64.LinuxRAM (put)

/-- Each input byte uses the shared ordinary-RAM translation and read grant. -/
theorem input_byte_mapped (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pointer status : BitVec 64) (mode : SATPMode) (imm : BitVec 12)
    (source : (rX_bits (r 10)).run s = .ok pointer s)
    (unmasked : (transform_effective_address
      (.Virtaddr (pointer + sign_extend (m := 64) imm)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + sign_extend (m := 64) imm)) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s
      (pointer + sign_extend (m := 64) imm) 1 (.Load .Data)) :
    (vmem_read (r 10) (sign_extend (m := 64) imm) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (Quic.RISCV64.LinuxRAM.mappedBytes mapping
        (pointer + sign_extend (m := 64) imm) 1)) s := by
  exact Quic.RISCV64.LinuxRAM.registerWidth1Read (r 10) source unmasked status mode
    atStatus mp user translation ram (by exact Nat.mod_one _)

theorem retire_load0 (s : Machine) (pc : BitVec 64) (data : BitVec 8)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00054283) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (0 : BitVec 12)) 1
      (.Load .Data) false false false).run (put s .nextPC (pc + 4#64)) =
        .ok (.Ok data) (put s .nextPC (pc + 4#64))) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x5 (data.zeroExtend 64)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.LOAD (0, r 10, r 5, true, 1))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (data.zeroExtend 64)) := by
    change (execute_LOAD 0 (r 10) (r 5) true 1).run staged = _
    exact execute_load0 staged data read
  have next : (put staged .x5 (data.zeroExtend 64)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x5 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00054283 _ pc (pc + 4#64) atPC
    fetched (decode_load0 s landingPads) effect next

/-- Fetched unsigned byte load at site 1. -/
theorem retire_load1 (s : Machine) (pc : BitVec 64) (data : BitVec 8)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00154303) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (1 : BitVec 12)) 1
      (.Load .Data) false false false).run (put s .nextPC (pc + 4#64)) =
        .ok (.Ok data) (put s .nextPC (pc + 4#64))) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x6 (data.zeroExtend 64)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.LOAD (1, r 10, r 6, true, 1))).run staged =
      .ok (.Retire_Success ()) (put staged .x6 (data.zeroExtend 64)) := by
    change (execute_LOAD 1 (r 10) (r 6) true 1).run staged = _
    exact execute_load1 staged data read
  have next : (put staged .x6 (data.zeroExtend 64)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x6 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00154303 _ pc (pc + 4#64) atPC
    fetched (decode_load1 s landingPads) effect next

/-- Fetched unsigned byte load at site 2. -/
theorem retire_load2 (s : Machine) (pc : BitVec 64) (data : BitVec 8)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00254383) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (read : (vmem_read (r 10) (sign_extend (m := 64) (2 : BitVec 12)) 1
      (.Load .Data) false false false).run (put s .nextPC (pc + 4#64)) =
        .ok (.Ok data) (put s .nextPC (pc + 4#64))) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x7 (data.zeroExtend 64)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.LOAD (2, r 10, r 7, true, 1))).run staged =
      .ok (.Retire_Success ()) (put staged .x7 (data.zeroExtend 64)) := by
    change (execute_LOAD 2 (r 10) (r 7) true 1).run staged = _
    exact execute_load2 staged data read
  have next : (put staged .x7 (data.zeroExtend 64)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x7 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00254383 _ pc (pc + 4#64) atPC
    fetched (decode_load2 s landingPads) effect next

theorem retire_shift16 (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (source : s.regs.get? .x5 = some value)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x02c2) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x5 (value <<< 16)) .PC (pc + 2#64)) := by
  let staged := put s .nextPC (pc + 2#64)
  have source' : staged.regs.get? .x5 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x5 _ (by decide)).trans source
  have effect : (executeSite (.C_SLLI (16, r 5))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (value <<< 16)) := by
    change (execute_SHIFTIOP 16 (r 5) (r 5) .SLLI).run staged = _
    exact execute_shift16 staged value source'
  have next : (put staged .x5 (value <<< 16)).regs.get? .nextPC = some (pc + 2#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x5 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x02c2 _ pc (pc + 2#64) atPC
    fetched (decode_shift16 s compressed) effect next

theorem retire_shift8 (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (source : s.regs.get? .x6 = some value)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x0322) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x6 (value <<< 8)) .PC (pc + 2#64)) := by
  let staged := put s .nextPC (pc + 2#64)
  have source' : staged.regs.get? .x6 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x6 _ (by decide)).trans source
  have effect : (executeSite (.C_SLLI (8, r 6))).run staged =
      .ok (.Retire_Success ()) (put staged .x6 (value <<< 8)) := by
    change (execute_SHIFTIOP 8 (r 6) (r 6) .SLLI).run staged = _
    exact execute_shift8 staged value source'
  have next : (put staged .x6 (value <<< 8)).regs.get? .nextPC = some (pc + 2#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x6 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x0322 _ pc (pc + 2#64) atPC
    fetched (decode_shift8 s compressed) effect next

theorem retire_or6 (s : Machine) (pc a b : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x6 = some b)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x0062e2b3) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x5 (a ||| b)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have ha' : staged.regs.get? .x5 = some a :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x5 _ (by decide)).trans ha
  have hb' : staged.regs.get? .x6 = some b :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x6 _ (by decide)).trans hb
  have effect : (executeSite (.RTYPE (r 6, r 5, r 5, .OR))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (a ||| b)) := by
    change (execute_RTYPE (r 6) (r 5) (r 5) .OR).run staged = _
    exact execute_or6 staged a b ha' hb'
  have next : (put staged .x5 (a ||| b)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x5 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x0062e2b3 _ pc (pc + 4#64) atPC
    fetched (decode_or1 s landingPads) effect next

theorem retire_or7 (s : Machine) (pc a b : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x7 = some b)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x0072e2b3) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x5 (a ||| b)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have ha' : staged.regs.get? .x5 = some a :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x5 _ (by decide)).trans ha
  have hb' : staged.regs.get? .x7 = some b :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x7 _ (by decide)).trans hb
  have effect : (executeSite (.RTYPE (r 7, r 5, r 5, .OR))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (a ||| b)) := by
    change (execute_RTYPE (r 7) (r 5) (r 5) .OR).run staged = _
    exact execute_or7 staged a b ha' hb'
  have next : (put staged .x5 (a ||| b)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x5 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x0072e2b3 _ pc (pc + 4#64) atPC
    fetched (decode_or2 s landingPads) effect next

theorem zero_status (s : Machine) :
    (execute_ITYPE 0 (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0) := rfl

private theorem permit_jump (s : Machine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

theorem return_to_link (s : Machine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (r 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (r 1)).run s = .ok () s := by
    simp [update_elp_state, noLandingPad]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl

theorem retire_zero (s : Machine) (pc : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x4501) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x10 0) .PC (pc + 2#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2#64)
  have effect : (executeSite (.C_LI (0, r 10))).run staged =
      .ok (.Retire_Success ()) (put staged .x10 0) := by
    change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run staged = _
    exact zero_status staged
  have next : (put staged .x10 0).regs.get? .nextPC = some (pc + 2#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x10 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x4501 _ pc (pc + 2#64) atPC
    fetched (decode_zero s compressed) effect next

theorem retire_return (s : Machine) (pc target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (link : s.regs.get? .x1 = some target)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x8082) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (stagedCompressed : (currentlyEnabled .Ext_Zca).run
      (put s .nextPC (pc + 2#64)) = .ok true (put s .nextPC (pc + 2#64)))
    (stagedLandingPads : (currentlyEnabled .Ext_Zicfilp).run
      (put s .nextPC (pc + 2#64)) = .ok false (put s .nextPC (pc + 2#64))) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .nextPC target) .PC target) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2#64)
  have atLink : staged.regs.get? .x1 = some target :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x1 _ (by decide)).trans link
  have atNext : staged.regs.get? .nextPC = some (pc + 2#64) :=
    Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  have effect : (executeSite (.C_JR (r 1))).run staged =
      .ok (.Retire_Success ()) (put staged .nextPC target) := by
    change (execute_JALR 0 (r 1) (r 0)).run staged = _
    exact return_to_link staged target _ atLink atNext aligned stagedCompressed stagedLandingPads
  have next : (put staged .nextPC target).regs.get? .nextPC = some target :=
    Quic.RISCV64.LinuxRAM.read_put staged .nextPC target
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x8082 _ pc target atPC
    fetched (decode_return s compressed) effect next

theorem retire_store64 (s : Machine) (pc address physical data : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x0055b023) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointer : s.regs.get? .x11 = some address)
    (source : s.regs.get? .x5 = some data)
    (aligned : address.toNat % 8 = 0)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite (put s .nextPC (pc + 4#64)) address physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.WordRAM.patchWord (put s .nextPC (pc + 4#64)) physical data) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have pointer' : staged.regs.get? .x11 = some address :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x11 _ (by decide)).trans pointer
  have source' : staged.regs.get? .x5 = some data :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x5 _ (by decide)).trans source
  have effect : (executeSite (.STORE (0, r 5, r 11, 8))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord staged physical data) := by
    change (execute_STORE 0 (r 5) (r 11) 8).run staged = _
    exact store64_mapped staged address physical data ram aligned pointer' source'
  have next : (Quic.RISCV64.WordRAM.patchWord staged physical data).regs.get? .nextPC =
      some (pc + 4#64) := by
    simpa [Quic.RISCV64.WordRAM.patchWord, Quic.RISCV64.LinuxRAM.patchRAM, List.range] using
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC (pc + 4#64))
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x0055b023 _ pc (pc + 4#64) atPC
    fetched (decode_store s landingPads) effect next

private theorem combine_append (a b c : BitVec 8) :
    ((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) ||| c.zeroExtend 64 =
    ((a ++ b) ++ c).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  intro hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getElem_append, BitVec.append_def]
  all_goals change _ = ((a ++ b) ++ c)[_]
  all_goals rw [BitVec.getElem_append] <;> simp [BitVec.getElem_append]
  all_goals change _ = (a ++ b)[_]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem append_value (a b c : BitVec 8) : ((a ++ b) ++ c).zeroExtend 64 =
    BitVec.ofNat 64 (65536 * a.toNat + 256 * b.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 64), BitVec.toNat_ofNat]
  change ((a ++ b) ++ c).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

/-- The instruction arithmetic computes the pinned ETHLIB value. -/
theorem arithmetic_reference (a b c : BitVec 8) :
    ((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) ||| c.zeroExtend 64 =
      BitVec.ofNat 64 (Quic.Get24.reference (UInt8.ofBitVec a) (UInt8.ofBitVec b) (UInt8.ofBitVec c)) := by
  rw [combine_append, append_value, Quic.Get24.reference_eq]
  rfl

end Quic.Get24.RISCV64
