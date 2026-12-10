import Models.QuicPut16RISCV64
import LeanRV64D.Fetch
import Proofs.RISCV64LinuxRAM
import Proofs.RISCV64StableRAM
import Reference.QuicPut16
noncomputable section
namespace Quic.Put16.RISCV64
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
theorem decode_load32 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00056603).run m = .ok (.LOAD (0, r 10, r 12, true, 4)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_load8 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00054603).run m = .ok (.LOAD (0, r 10, r 12, true, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_shift8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8221).run m = .ok (.C_SRLI (8, c 4)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, compressed, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store0 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00c58023).run m = .ok (.STORE (0, r 12, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode_store1 (m : Machine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00c580a3).run m = .ok (.STORE (1, r 12, r 11, 1)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register, pause_enabled, landingPads, ↓reduceIte]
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

theorem shift8 (s : Machine) (v : BitVec 64) (known : s.regs.get? .x12 = some v) :
    (execute_SHIFTIOP 8 (r 12) (r 12) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x12 (v >>> 8)) := by
  have read : (rX_bits (r 12)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem expand_shift : execute_C_SRLI 8 (c 4) =
    .ExecuteAs (.SHIFTIOP (8, r 12, r 12, .SRLI)) := rfl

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

theorem load32 (s : Machine) (data : BitVec 32)
    (read : (vmem_read (r 10) 0 4 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 12) true 4).run s =
      .ok (.Retire_Success ()) (put s .x12 (data.zeroExtend 64)) := by
  have assertWidth : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, assertWidth, imm]
  erw [read]
  rfl

theorem load8 (s : Machine) (data : BitVec 8)
    (read : (vmem_read (r 10) 0 1 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 12) true 1).run s =
      .ok (.Retire_Success ()) (put s .x12 (data.zeroExtend 64)) := by
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, assertWidth, imm]
  erw [read]
  rfl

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

/-- The scoped dispatcher selects the pinned Sail instruction handlers. -/
theorem dispatch_load32 : executeSite (.LOAD (0, r 10, r 12, true, 4)) =
    execute_LOAD 0 (r 10) (r 12) true 4 := rfl

theorem dispatch_load8 : executeSite (.LOAD (0, r 10, r 12, true, 1)) =
    execute_LOAD 0 (r 10) (r 12) true 1 := rfl

theorem dispatch_shift8 : executeSite (.C_SRLI (8, c 4)) =
    execute_SHIFTIOP 8 (r 12) (r 12) .SRLI := rfl

theorem dispatch_store0 : executeSite (.STORE (0, r 12, r 11, 1)) =
    execute_STORE 0 (r 12) (r 11) 1 := rfl

theorem dispatch_store1 : executeSite (.STORE (1, r 12, r 11, 1)) =
    execute_STORE 1 (r 12) (r 11) 1 := rfl

theorem dispatch_zero : executeSite (.C_LI (0, r 10)) =
    execute_ITYPE 0 (r 0) (r 10) .ADDI := rfl

theorem dispatch_return : executeSite (.C_JR (r 1)) =
    execute_JALR 0 (r 1) (r 0) := rfl

/-- Load from mapped RAM, given the platform's translation and access grants. -/
theorem load32_mapped (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pointer : BitVec 64) (status : BitVec 64) (mode : SATPMode)
    (source : (rX_bits (r 10)).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run s =
      .ok (.Virtaddr pointer) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s pointer 4 (.Load .Data))
    (aligned : pointer.toNat % 4 = 0) :
    (execute_LOAD 0 (r 10) (r 12) true 4).run s =
      .ok (.Retire_Success ()) (put s .x12 ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64)) := by
  have unmasked' : (transform_effective_address (.Virtaddr (pointer + 0#64)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + 0#64)) s := by simpa using unmasked
  have ram' : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s (pointer + 0#64) 4 (.Load .Data) := by
    simpa using ram
  have aligned' : (pointer + 0#64).toNat % 4 = 0 := by simpa using aligned
  have grant := Quic.RISCV64.LinuxRAM.registerWidth4Read (r 10) source unmasked' status mode
    atStatus mp user translation ram' aligned'
  simp only [BitVec.add_zero] at grant
  exact load32 s _ grant

/-- Load from mapped RAM, given the platform's translation and access grants. -/
theorem load8_mapped (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pointer : BitVec 64) (status : BitVec 64) (mode : SATPMode)
    (source : (rX_bits (r 10)).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run s =
      .ok (.Virtaddr pointer) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s pointer 1 (.Load .Data))
    (aligned : pointer.toNat % 1 = 0) :
    (execute_LOAD 0 (r 10) (r 12) true 1).run s =
      .ok (.Retire_Success ()) (put s .x12 ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 1).zeroExtend 64)) := by
  have unmasked' : (transform_effective_address (.Virtaddr (pointer + 0#64)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + 0#64)) s := by simpa using unmasked
  have ram' : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s (pointer + 0#64) 1 (.Load .Data) := by
    simpa using ram
  have aligned' : (pointer + 0#64).toNat % 1 = 0 := by simpa using aligned
  have grant := Quic.RISCV64.LinuxRAM.registerWidth1Read (r 10) source unmasked' status mode
    atStatus mp user translation ram' aligned'
  simp only [BitVec.add_zero] at grant
  exact load8 s _ grant

/-- Store the low byte through Sail's ordinary mapped RAM boundary. -/
theorem store_mapped (s : Machine) (pointer physical data : BitVec 64)
    (imm : BitVec 12) (src : BitVec 5)
    (pointerRead : (rX_bits (r 11)).run s = .ok pointer s)
    (sourceRead : (rX_bits (r src)).run s = .ok data s)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite s
      (pointer + sign_extend (m := 64) imm) physical) :
    (execute_STORE imm (r src) (r 11) 1).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM s physical (data.truncate 8)) := by
  apply store_byte s _ imm src data sourceRead
  exact Quic.RISCV64.LinuxRAM.registerByteWrite (r 11) pointerRead ram (data.truncate 8)

theorem retire_shift8 (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (input : s.regs.get? .x12 = some value)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x8221) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x12 (value >>> 8)) .PC (pc + 2#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2#64)
  have source : staged.regs.get? .x12 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x12 _ (by decide)).trans input
  have effect : (executeSite (.C_SRLI (8, c 4))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (value >>> 8)) := by
    rw [dispatch_shift8]
    exact shift8 staged value source
  have next : (put staged .x12 (value >>> 8)).regs.get? .nextPC = some (pc + 2#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x12 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x8221 _ pc (pc + 2#64) atPC
    fetched (decode_shift8 s compressed) effect next


theorem retire_zero (s : Machine) (pc : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x4501) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x10 0) .PC (pc + 2#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2#64)
  have effect : (executeSite (.C_LI (0, r 10))).run staged =
      .ok (.Retire_Success ()) (put staged .x10 0) := by
    rw [dispatch_zero]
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
    rw [dispatch_return]
    exact return_to_link staged target _ atLink atNext aligned stagedCompressed stagedLandingPads
  have next : (put staged .nextPC target).regs.get? .nextPC = some target :=
    Quic.RISCV64.LinuxRAM.read_put staged .nextPC target
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x8082 _ pc target atPC
    fetched (decode_return s compressed) effect next

theorem retire_store0 (s : Machine) (pc pointer physical data : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00c58023) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointerRead : (rX_bits (r 11)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (sourceRead : (rX_bits (r 12)).run (put s .nextPC (pc + 4#64)) =
      .ok data (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put s .nextPC (pc + 4#64))
      (pointer + sign_extend (m := 64) (0 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM (put s .nextPC (pc + 4#64))
        physical (data.truncate 8)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.STORE (0, r 12, r 11, 1))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)) := by
    rw [dispatch_store0]
    exact store_mapped staged pointer physical data 0 12 pointerRead sourceRead ram
  have next : (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)).regs.get? .nextPC =
      some (pc + 4#64) := Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00c58023 _ pc (pc + 4#64) atPC
    fetched (decode_store0 s landingPads) effect next

theorem retire_store1 (s : Machine) (pc pointer physical data : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00c580a3) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointerRead : (rX_bits (r 11)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (sourceRead : (rX_bits (r 12)).run (put s .nextPC (pc + 4#64)) =
      .ok data (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put s .nextPC (pc + 4#64))
      (pointer + sign_extend (m := 64) (1 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM (put s .nextPC (pc + 4#64))
        physical (data.truncate 8)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.STORE (1, r 12, r 11, 1))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)) := by
    rw [dispatch_store1]
    exact store_mapped staged pointer physical data 1 12 pointerRead sourceRead ram
  have next : (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)).regs.get? .nextPC =
      some (pc + 4#64) := Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00c580a3 _ pc (pc + 4#64) atPC
    fetched (decode_store1 s landingPads) effect next

theorem retire_load32 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc pointer status : BitVec 64) (mode : SATPMode)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00056603) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (source : (rX_bits (r 10)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run
      (put s .nextPC (pc + 4#64)) = .ok (.Virtaddr pointer) (put s .nextPC (pc + 4#64)))
    (atStatus : (put s .nextPC (pc + 4#64)).regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (put s .nextPC (pc + 4#64)).regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run (put s .nextPC (pc + 4#64)) =
      .ok mode (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping (put s .nextPC (pc + 4#64)) pointer 4 (.Load .Data))
    (aligned : pointer.toNat % 4 = 0) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x12
        ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.LOAD (0, r 10, r 12, true, 4))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64)) := by
    rw [dispatch_load32]
    exact load32_mapped staged mapping pointer status mode source unmasked atStatus mp user translation ram aligned
  have next : (put staged .x12 ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64)).regs.get? .nextPC =
      some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x12 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00056603 _ pc (pc + 4#64) atPC
    fetched (decode_load32 s landingPads) effect next


theorem retire_load8 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc pointer status : BitVec 64) (mode : SATPMode)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00054603) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (source : (rX_bits (r 10)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run
      (put s .nextPC (pc + 4#64)) = .ok (.Virtaddr pointer) (put s .nextPC (pc + 4#64)))
    (atStatus : (put s .nextPC (pc + 4#64)).regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (put s .nextPC (pc + 4#64)).regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run (put s .nextPC (pc + 4#64)) =
      .ok mode (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping (put s .nextPC (pc + 4#64)) pointer 1 (.Load .Data))
    (aligned : pointer.toNat % 1 = 0) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x12
        ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 1).zeroExtend 64)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.LOAD (0, r 10, r 12, true, 1))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 1).zeroExtend 64)) := by
    rw [dispatch_load8]
    exact load8_mapped staged mapping pointer status mode source unmasked atStatus mp user translation ram aligned
  have next : (put staged .x12 ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 1).zeroExtend 64)).regs.get? .nextPC =
      some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x12 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00054603 _ pc (pc + 4#64) atPC
    fetched (decode_load8 s landingPads) effect next

/-- Sail operand reads agree with the corresponding general registers. -/
theorem read_output_pointer (s : Machine) (value : BitVec 64)
    (known : s.regs.get? .x11 = some value) :
    (rX_bits (r 11)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    Quic.RISCV64.LinuxRAM.run_read s .x11 value known]

theorem read_work_register (s : Machine) (value : BitVec 64)
    (known : s.regs.get? .x12 = some value) :
    (rX_bits (r 12)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    Quic.RISCV64.LinuxRAM.run_read s .x12 value known]

/-- The initial load and shift compose with their actual pinned handlers.
The mapping and fetch grants are explicit platform premises. -/
theorem load32_then_shift (s s1 : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc pointer status : BitVec 64) (mode : SATPMode)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00056603) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (source : (rX_bits (r 10)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run
      (put s .nextPC (pc + 4#64)) = .ok (.Virtaddr pointer) (put s .nextPC (pc + 4#64)))
    (atStatus : (put s .nextPC (pc + 4#64)).regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (put s .nextPC (pc + 4#64)).regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run (put s .nextPC (pc + 4#64)) =
      .ok mode (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping (put s .nextPC (pc + 4#64)) pointer 4 (.Load .Data))
    (aligned : pointer.toNat % 4 = 0)
    (s1eq : s1 = put (put (put s .nextPC (pc + 4#64)) .x12
      ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64)) .PC (pc + 4#64))
    (fetchedShift : (fetch ()).run s1 = .ok (.F_RVC 0x8221) s1)
    (compressed : (currentlyEnabled .Ext_Zca).run s1 = .ok true s1) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s = .ok true s1 ∧
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s1 =
      .ok true (put (put (put s1 .nextPC ((pc + 4#64) + 2#64)) .x12
        (((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64) >>> 8))
        .PC ((pc + 4#64) + 2#64)) := by
  have h0 := retire_load32 s mapping pc pointer status mode atPC fetched landingPads source
    unmasked atStatus mp user translation ram aligned
  have pc1 : s1.regs.get? .PC = some (pc + 4#64) := by
    rw [s1eq]
    exact Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have input1 : s1.regs.get? .x12 = some ((Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 4).zeroExtend 64) := by
    rw [s1eq]
    exact (Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x12 _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put _ .x12 _)
  constructor
  · simpa [s1eq] using h0
  · exact retire_shift8 s1 (pc + 4#64) _ pc1 input1 fetchedShift compressed

/-- Shift into x12 and store its low byte; the store operands are derived
from the previous register state rather than assumed as Sail read results. -/
theorem shift_then_store0 (s s2 : Machine) (pc value pointer physical : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (input : s.regs.get? .x12 = some value)
    (output : s.regs.get? .x11 = some pointer)
    (fetchedShift : (fetch ()).run s = .ok (.F_RVC 0x8221) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (s2eq : s2 = put (put (put s .nextPC (pc + 2#64)) .x12 (value >>> 8)) .PC (pc + 2#64))
    (fetchedStore : (fetch ()).run s2 = .ok (.F_Base 0x00c58023) s2)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s2 = .ok false s2)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put s2 .nextPC ((pc + 2#64) + 4#64))
      (pointer + sign_extend (m := 64) (0 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s = .ok true s2 ∧
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s2 =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM
        (put s2 .nextPC ((pc + 2#64) + 4#64)) physical ((value >>> 8).truncate 8))
        .PC ((pc + 2#64) + 4#64)) := by
  have pc2 : s2.regs.get? .PC = some (pc + 2#64) := by
    rw [s2eq]
    exact Quic.RISCV64.LinuxRAM.read_put _ .PC _
  let staged := put s2 .nextPC ((pc + 2#64) + 4#64)
  have output2 : staged.regs.get? .x11 = some pointer := by
    simp [staged, s2eq, put, Std.ExtDHashMap.get?_insert, output]
  have data2 : staged.regs.get? .x12 = some (value >>> 8) := by
    simp [staged, s2eq, put, Std.ExtDHashMap.get?_insert]
  constructor
  · simpa [s2eq] using retire_shift8 s pc value atPC input fetchedShift compressed
  · exact retire_store0 s2 (pc + 2#64) pointer physical (value >>> 8) pc2 fetchedStore landingPads
      (read_output_pointer staged pointer output2) (read_work_register staged (value >>> 8) data2) ram

/-- Every instruction of the first load/shift/store prefix preserves the
platform's page-table and code/input footprint when the store is disjoint. -/
theorem frame_first_three (s : Machine) (pc value physical : BitVec 64)
    (footprint : Nat → Prop) (separate : ¬ footprint physical.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s
      (afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc physical
        ((value >>> 8).truncate 8)) := by
  let s1 := afterLoad32 s pc value
  let s2 := afterShift8 s1 pc value
  have h1 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s s1 := by
    dsimp [s1, afterLoad32]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_put footprint _ .x12 _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  have h2 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s1 s2 := by
    dsimp [s2, afterShift8]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s1 .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_put footprint _ .x12 _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  have h3 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s2
      (afterStore0 s2 pc physical ((value >>> 8).truncate 8)) := by
    dsimp [afterStore0]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s2 .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_patch footprint _ physical _ separate))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  exact Quic.RISCV64.LinuxRAM.frame_trans (Quic.RISCV64.LinuxRAM.frame_trans h1 h2) h3

/-- The remainder of the modeled call preserves the same platform frame. -/
theorem frame_last_four (s : Machine) (pc value physical target : BitVec 64)
    (footprint : Nat → Prop) (separate : ¬ footprint physical.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s
      (afterReturn (afterZero (afterStore1 (afterLoad8 s pc value) pc physical (value.truncate 8)) pc) pc target) := by
  let s1 := afterLoad8 s pc value
  let s2 := afterStore1 s1 pc physical (value.truncate 8)
  let s3 := afterZero s2 pc
  have h1 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s s1 := by
    dsimp [s1, afterLoad8]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_put footprint _ .x12 _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  have h2 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s1 s2 := by
    dsimp [s2, afterStore1]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s1 .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_patch footprint _ physical _ separate))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  have h3 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s2 s3 := by
    dsimp [s3, afterZero]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s2 .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_put footprint _ .x10 _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  have h4 : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s3 (afterReturn s3 pc target) := by
    dsimp [afterReturn]
    apply Quic.RISCV64.LinuxRAM.frame_trans
      (Quic.RISCV64.LinuxRAM.frame_trans
        (Quic.RISCV64.LinuxRAM.frame_put footprint s3 .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
        (Quic.RISCV64.LinuxRAM.frame_put footprint _ .nextPC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])))
    exact Quic.RISCV64.LinuxRAM.frame_put footprint _ .PC _ (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
  exact Quic.RISCV64.LinuxRAM.frame_trans (Quic.RISCV64.LinuxRAM.frame_trans
    (Quic.RISCV64.LinuxRAM.frame_trans h1 h2) h3) h4

/-- The complete modeled register and store transformation preserves the
platform frame when neither physical output byte aliases its footprint. -/
theorem expectedState_frame (s : Machine)
    (pc value32 value8 firstPhysical secondPhysical target : BitVec 64)
    (footprint : Nat → Prop) (firstSeparate : ¬ footprint firstPhysical.toNat)
    (secondSeparate : ¬ footprint secondPhysical.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s
      (expectedState s pc value32 value8 firstPhysical secondPhysical target) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans
    (frame_first_three s pc value32 firstPhysical footprint firstSeparate)
    (frame_last_four _ pc value8 secondPhysical target footprint secondSeparate)

/-- The seven-effect final state returns to the link target, reports success,
and changes physical RAM only at the two output locations. -/
theorem expectedState_result (s : Machine)
    (pc value32 value8 firstPhysical secondPhysical target : BitVec 64) :
    (expectedState s pc value32 value8 firstPhysical secondPhysical target).regs.get? .PC = some target ∧
    (expectedState s pc value32 value8 firstPhysical secondPhysical target).regs.get? .x10 = some 0 ∧
    (expectedState s pc value32 value8 firstPhysical secondPhysical target).mem =
      (s.mem.insert firstPhysical.toNat ((value32 >>> 8).truncate 8)).insert
        secondPhysical.toNat (value8.truncate 8) := by
  simp [expectedState, afterLoad32, afterShift8, afterStore0, afterLoad8, afterStore1,
    afterZero, afterReturn, Quic.RISCV64.LinuxRAM.put, Quic.RISCV64.LinuxRAM.patchRAM,
    Std.ExtDHashMap.get?_insert]

set_option linter.unusedSimpArgs false in
/-- The two Sail load widths select the intended little-endian source bytes. -/
theorem mapped_load32_high_byte (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (a : BitVec 64) :
    (((Quic.RISCV64.LinuxRAM.mappedBytes mapping a 4).zeroExtend 64 >>> 8).truncate 8) =
      mapping.byteAt (a + 1#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [Quic.RISCV64.LinuxRAM.mappedBytes, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 8
  · simp only [h, decide_true, Bool.true_and, show 8 + i < 64 by omega]
    rw [BitVec.getLsbD_append]
    simp only [show ¬8 + i < 8 by omega, ite_false, Nat.add_sub_cancel_left]
    rw [BitVec.getLsbD_append]
    simp [h, BitVec.getLsbD_eq_getElem h]
  · simp [h]

theorem mapped_load8_low_byte (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (a : BitVec 64) :
    ((Quic.RISCV64.LinuxRAM.mappedBytes mapping a 1).zeroExtend 64).truncate 8 =
      mapping.byteAt a := by
  simp [Quic.RISCV64.LinuxRAM.mappedBytes]

set_option linter.unusedSimpArgs false in
theorem mapped_input64_low (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (a : BitVec 64) :
    (Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8).truncate 8 = mapping.byteAt a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [Quic.RISCV64.LinuxRAM.mappedBytes, BitVec.getLsbD_setWidth]
  by_cases h : i < 8
  · simp only [h, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [h, BitVec.getLsbD_eq_getElem h]
  · simp [h]

set_option linter.unusedSimpArgs false in
theorem mapped_input64_next (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (a : BitVec 64) :
    ((Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8 >>> 8).truncate 8) =
      mapping.byteAt (a + 1#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [Quic.RISCV64.LinuxRAM.mappedBytes, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 8
  · simp only [h, decide_true, Bool.true_and, show 8 + i < 64 by omega]
    rw [BitVec.getLsbD_append]
    simp only [show ¬8 + i < 8 by omega, ite_false, Nat.add_sub_cancel_left]
    rw [BitVec.getLsbD_append]
    simp [h, BitVec.getLsbD_eq_getElem h]
  · simp [h]

/-- The two selected source bytes agree with the pinned EthLib reference. -/
theorem mapped_reference (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (a : BitVec 64) :
    (Quic.Put16.reference (UInt64.ofNat (Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8).toNat)).toList =
      [UInt8.ofNat (mapping.byteAt (a + 1#64)).toNat, UInt8.ofNat (mapping.byteAt a).toNat] := by
  rw [Quic.Put16.reference_bytes]
  simp only [List.cons.injEq, and_true]
  constructor <;> apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i
  all_goals simp only [UInt8.toBitVec_ofNat', BitVec.getLsbD_ofNat]
  all_goals simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8).isLt]
  all_goals intro bound
  · change (decide (i < 8) && ((Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8).toNat / 256).testBit i) = _
    rw [show 256 = 2 ^ 8 by decide, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    have same := congrArg (fun b : BitVec 8 => b.getLsbD i) (mapped_input64_next mapping a)
    simp [BitVec.getLsbD_ushiftRight, bound] at same
    simpa [bound, Nat.add_comm, BitVec.testBit_toNat, ← BitVec.getLsbD_eq_getElem] using same
  · change (decide (i < 8) && (Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8).toNat.testBit i) = _
    rw [BitVec.testBit_toNat]
    have same := congrArg (fun b : BitVec 8 => b.getLsbD i) (mapped_input64_low mapping a)
    simp [bound] at same
    simpa [bound, Nat.add_comm, BitVec.testBit_toNat, ← BitVec.getLsbD_eq_getElem] using same

/-- The actual store operand bytes are the EthLib encoding of all 64-bit inputs. -/
theorem store_operands_match_reference (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (a : BitVec 64) :
    (Quic.Put16.reference (UInt64.ofNat (Quic.RISCV64.LinuxRAM.mappedBytes mapping a 8).toNat)).toList =
      [UInt8.ofNat (((Quic.RISCV64.LinuxRAM.mappedBytes mapping a 4).zeroExtend 64 >>> 8).truncate 8).toNat,
       UInt8.ofNat (((Quic.RISCV64.LinuxRAM.mappedBytes mapping a 1).zeroExtend 64).truncate 8).toNat] := by
  rw [mapped_load32_high_byte, mapped_load8_low_byte]
  exact mapped_reference mapping a

/-- Two distinct output stores preserve every other physical RAM byte. -/
theorem two_output_stores_frame (s : Machine) (a b : BitVec 64)
    (x y : BitVec 8) (index : Nat)
    (ha : index ≠ a.toNat) (hb : index ≠ b.toNat) :
    (Quic.RISCV64.LinuxRAM.patchRAM (Quic.RISCV64.LinuxRAM.patchRAM s a x) b y).mem[index]? =
      s.mem[index]? := by
  rw [Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ hb]
  exact Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ ha

/-- The second output store cannot change the first byte at a distinct physical address. -/
theorem two_output_stores_first (s : Machine) (a b : BitVec 64)
    (x y : BitVec 8) (different : a.toNat ≠ b.toNat) :
    (Quic.RISCV64.LinuxRAM.patchRAM (Quic.RISCV64.LinuxRAM.patchRAM s a x) b y).mem[a.toNat]? =
      some x := by
  rw [Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ different]
  exact Quic.RISCV64.LinuxRAM.patchRAM_at _ _ _

/-- Register updates do not alter physical memory, including instruction bytes. -/
theorem register_update_preserves_ram (s : Machine) (reg : Register) (value : RegisterType reg) :
    (Quic.RISCV64.LinuxRAM.put s reg value).mem = s.mem := rfl

/-- Every granted physical instruction byte remains unchanged across both stores.
The caller/loader supplies the absence of physical aliases between writable
output and executable storage; virtual inequality alone does not imply it. -/
theorem two_output_stores_preserve_code (s : Machine) (a b : BitVec 64)
    (x y : BitVec 8) (code : Nat → Prop)
    (disjointA : ∀ index, code index → index ≠ a.toNat)
    (disjointB : ∀ index, code index → index ≠ b.toNat) :
    ∀ index, code index →
      (Quic.RISCV64.LinuxRAM.patchRAM (Quic.RISCV64.LinuxRAM.patchRAM s a x) b y).mem[index]? =
        s.mem[index]? := by
  intro index inCode
  exact two_output_stores_frame s a b x y index (disjointA index inCode) (disjointB index inCode)

/-- Sequential composition only: the seven site premises must be established
from mapped memory and fetch invariants, not assumed as an equal contract. -/
theorem retire_seven (s0 s1 s2 s3 s4 s5 s6 s7 : Machine)
    (h0 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s0 = .ok true s1)
    (h1 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s1 = .ok true s2)
    (h2 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s2 = .ok true s3)
    (h3 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s3 = .ok true s4)
    (h4 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s4 = .ok true s5)
    (h5 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s5 = .ok true s6)
    (h6 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s6 = .ok true s7) :
    (retireSteps 7).run s0 = .ok true s7 := by
  simp only [retireSteps, run_bind, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, run_pure]

end Quic.Put16.RISCV64
