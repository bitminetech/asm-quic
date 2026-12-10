import Models.QuicPut24RISCV64
import LeanRV64D.Fetch
import Proofs.RISCV64LinuxRAM
import Proofs.RISCV64StableRAM
import Proofs.QuicPut24Reference

noncomputable section
namespace Quic.Put24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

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

theorem image_sites :
    (imageBytes.drop 0).take 2 = [0x10, 0x61] ∧
    (imageBytes.drop 2).take 4 = [0x93, 0x52, 0x06, 0x01] ∧
    (imageBytes.drop 6).take 4 = [0x23, 0x80, 0x55, 0x00] ∧
    (imageBytes.drop 10).take 4 = [0x93, 0x52, 0x86, 0x00] ∧
    (imageBytes.drop 14).take 4 = [0xa3, 0x80, 0x55, 0x00] ∧
    (imageBytes.drop 18).take 4 = [0x23, 0x81, 0xc5, 0x00] ∧
    (imageBytes.drop 22).take 2 = [0x01, 0x45] ∧
    (imageBytes.drop 24).take 2 = [0x82, 0x80] := by
  decide +kernel

/-- Load from mapped RAM, given the platform's translation and access grants. -/
theorem load_mapped (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pointer : BitVec 64) (status : BitVec 64) (mode : SATPMode)
    (source : (rX_bits (r 10)).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run s =
      .ok (.Virtaddr pointer) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s pointer 8 (.Load .Data))
    (aligned : pointer.toNat % 8 = 0) :
    (execute_LOAD 0 (r 10) (r 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) := by
  have unmasked' : (transform_effective_address (.Virtaddr (pointer + 0#64)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + 0#64)) s := by simpa using unmasked
  have ram' : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s (pointer + 0#64) 8 (.Load .Data) := by
    simpa using ram
  have aligned' : (pointer + 0#64).toNat % 8 = 0 := by simpa using aligned
  have grant := Quic.RISCV64.LinuxRAM.registerWordRead (r 10) source unmasked' status mode
    atStatus mp user translation ram' aligned'
  simp only [BitVec.add_zero] at grant
  exact load_word s _ grant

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

/-- Site-family dispatch for this helper. Unsupported instructions fail closed.
    Correspondence with the upstream generic dispatcher requires the separately
    pinned dispatch extraction; this definition does not assert that boundary. -/
theorem dispatch_load : executeSite (.C_LD (0, c 2, c 4)) =
    execute_LOAD 0 (r 10) (r 12) false 8 := rfl

theorem dispatch_shift16 : executeSite (.SHIFTIOP (16, r 12, r 5, .SRLI)) =
    execute_SHIFTIOP 16 (r 12) (r 5) .SRLI := rfl

theorem dispatch_shift8 : executeSite (.SHIFTIOP (8, r 12, r 5, .SRLI)) =
    execute_SHIFTIOP 8 (r 12) (r 5) .SRLI := rfl

theorem dispatch_store0 : executeSite (.STORE (0, r 5, r 11, 1)) =
    execute_STORE 0 (r 5) (r 11) 1 := rfl

theorem dispatch_store1 : executeSite (.STORE (1, r 5, r 11, 1)) =
    execute_STORE 1 (r 5) (r 11) 1 := rfl

theorem dispatch_store2 : executeSite (.STORE (2, r 12, r 11, 1)) =
    execute_STORE 2 (r 12) (r 11) 1 := rfl

theorem dispatch_zero : executeSite (.C_LI (0, r 10)) =
    execute_ITYPE 0 (r 0) (r 10) .ADDI := rfl

theorem dispatch_return : executeSite (.C_JR (r 1)) =
    execute_JALR 0 (r 1) (r 0) := rfl

/-- A fetched 16-bit shift retires through the selected Sail handler. -/
theorem retire_shift16 (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (input : s.regs.get? .x12 = some value)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x01065293) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x5 (value >>> 16)) .PC (pc + 4#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 4#64)
  have source : staged.regs.get? .x12 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x12 _ (by decide)).trans input
  have effect : (executeSite (.SHIFTIOP (16, r 12, r 5, .SRLI))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (value >>> 16)) := by
    rw [dispatch_shift16]
    exact shift16 staged value source
  have next : (put staged .x5 (value >>> 16)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x5 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x01065293 _ pc (pc + 4#64) atPC
    fetched (decode_shift16 s landingPads) effect next

/-- A fetched 8-bit shift retires through the selected Sail handler. -/
theorem retire_shift8 (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (input : s.regs.get? .x12 = some value)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00865293) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x5 (value >>> 8)) .PC (pc + 4#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 4#64)
  have source : staged.regs.get? .x12 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x12 _ (by decide)).trans input
  have effect : (executeSite (.SHIFTIOP (8, r 12, r 5, .SRLI))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (value >>> 8)) := by
    rw [dispatch_shift8]
    exact shift8 staged value source
  have next : (put staged .x5 (value >>> 8)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x5 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00865293 _ pc (pc + 4#64) atPC
    fetched (decode_shift8 s landingPads) effect next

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
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00558023) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointerRead : (rX_bits (r 11)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (sourceRead : (rX_bits (r 5)).run (put s .nextPC (pc + 4#64)) =
      .ok data (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put s .nextPC (pc + 4#64))
      (pointer + sign_extend (m := 64) (0 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM (put s .nextPC (pc + 4#64))
        physical (data.truncate 8)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.STORE (0, r 5, r 11, 1))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)) := by
    rw [dispatch_store0]
    exact store_mapped staged pointer physical data 0 5 pointerRead sourceRead ram
  have next : (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)).regs.get? .nextPC =
      some (pc + 4#64) := Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00558023 _ pc (pc + 4#64) atPC
    fetched (decode_store0 s landingPads) effect next

theorem retire_store1 (s : Machine) (pc pointer physical data : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x005580a3) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointerRead : (rX_bits (r 11)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (sourceRead : (rX_bits (r 5)).run (put s .nextPC (pc + 4#64)) =
      .ok data (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put s .nextPC (pc + 4#64))
      (pointer + sign_extend (m := 64) (1 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM (put s .nextPC (pc + 4#64))
        physical (data.truncate 8)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.STORE (1, r 5, r 11, 1))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)) := by
    rw [dispatch_store1]
    exact store_mapped staged pointer physical data 1 5 pointerRead sourceRead ram
  have next : (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)).regs.get? .nextPC =
      some (pc + 4#64) := Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x005580a3 _ pc (pc + 4#64) atPC
    fetched (decode_store1 s landingPads) effect next

theorem retire_store2 (s : Machine) (pc pointer physical data : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00c58123) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointerRead : (rX_bits (r 11)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (sourceRead : (rX_bits (r 12)).run (put s .nextPC (pc + 4#64)) =
      .ok data (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put s .nextPC (pc + 4#64))
      (pointer + sign_extend (m := 64) (2 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM (put s .nextPC (pc + 4#64))
        physical (data.truncate 8)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.STORE (2, r 12, r 11, 1))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)) := by
    rw [dispatch_store2]
    exact store_mapped staged pointer physical data 2 12 pointerRead sourceRead ram
  have next : (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)).regs.get? .nextPC =
      some (pc + 4#64) := Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00c58123 _ pc (pc + 4#64) atPC
    fetched (decode_store2 s landingPads) effect next

theorem retire_load (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc pointer status : BitVec 64) (mode : SATPMode)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC 0x6110) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (source : (rX_bits (r 10)).run (put s .nextPC (pc + 2#64)) =
      .ok pointer (put s .nextPC (pc + 2#64)))
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run
      (put s .nextPC (pc + 2#64)) = .ok (.Virtaddr pointer) (put s .nextPC (pc + 2#64)))
    (atStatus : (put s .nextPC (pc + 2#64)).regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (put s .nextPC (pc + 2#64)).regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run (put s .nextPC (pc + 2#64)) =
      .ok mode (put s .nextPC (pc + 2#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping (put s .nextPC (pc + 2#64)) pointer 8 (.Load .Data))
    (aligned : pointer.toNat % 8 = 0) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .x12
        (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) .PC (pc + 2#64)) := by
  let staged := put s .nextPC (pc + 2#64)
  have effect : (executeSite (.C_LD (0, c 2, c 4))).run staged =
      .ok (.Retire_Success ()) (put staged .x12 (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) := by
    rw [dispatch_load]
    exact load_mapped staged mapping pointer status mode source unmasked atStatus mp user translation ram aligned
  have next : (put staged .x12 (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)).regs.get? .nextPC =
      some (pc + 2#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x12 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_compressed executeSite 0x6110 _ pc (pc + 2#64) atPC
    fetched (decode_load s compressed) effect next

/-- The return fetch requires an ordinary executable granule, but imposes
    no condition on its two bytes following the compressed return. -/
theorem fetch_return (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (upper : BitVec 16) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x8082 upper) :
    (fetch ()).run s = .ok (.F_RVC 0x8082) s := by
  have result := Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x8082 upper atPC aligned compressed grant
  exact result

/-- Return fetch grants cover the actual granule while constraining only the
    two bytes of the return instruction. The enclosing loader supplies these grants. -/
structure ReturnFetchGrant (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (s : Machine) (pc : BitVec 64) : Prop where
  instructionBytes : Quic.RISCV64.LinuxRAM.mappedBytes mapping pc 2 = 0x8082
  word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
    Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s pc 4 (.InstructionFetch ())
  low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
    Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s pc 2 (.InstructionFetch ())

theorem fetch_return_from_code (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : ReturnFetchGrant mapping s pc) :
    (fetch ()).run s = .ok (.F_RVC 0x8082) s := by
  let upper := Quic.RISCV64.LinuxRAM.mappedBytes mapping (pc + 2#64) 2
  have granules : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x8082 upper := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      refine ⟨grant.word h, ?_⟩
      rw [Quic.RISCV64.LinuxRAM.mappedBytes_four, grant.instructionBytes]
    · intro h
      exact ⟨grant.low h, grant.instructionBytes⟩
    · intro _ full
      have short : isRVC (0x8082 : BitVec 16) = true := by decide +kernel
      rw [short] at full
      cases full
  exact fetch_return s mapping pc upper atPC aligned compressed granules

theorem fetch_shift16 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x5293 0x0106) :
    (fetch ()).run s = .ok (.F_Base 0x01065293) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x5293 0x0106 atPC aligned compressed grant

theorem fetch_shift8 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x5293 0x0086) :
    (fetch ()).run s = .ok (.F_Base 0x00865293) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x5293 0x0086 atPC aligned compressed grant

theorem fetch_store0 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x8023 0x0055) :
    (fetch ()).run s = .ok (.F_Base 0x00558023) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x8023 0x0055 atPC aligned compressed grant

theorem fetch_store1 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x80a3 0x0055) :
    (fetch ()).run s = .ok (.F_Base 0x005580a3) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x80a3 0x0055 atPC aligned compressed grant

theorem fetch_store2 (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x8123 0x00c5) :
    (fetch ()).run s = .ok (.F_Base 0x00c58123) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x8123 0x00c5 atPC aligned compressed grant

theorem fetch_load (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (upper : BitVec 16) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x6110 upper) :
    (fetch ()).run s = .ok (.F_RVC 0x6110) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x6110 upper atPC aligned compressed grant

theorem fetch_zero (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc : BitVec 64) (upper : BitVec 16) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s pc 0x4501 upper) :
    (fetch ()).run s = .ok (.F_RVC 0x4501) s := by
  exact Quic.RISCV64.LinuxRAM.fetch_from_mapping pc 0x4501 upper atPC aligned compressed grant

/-- The three successful stores modify only the selected physical bytes. -/
def outputMemory (s : Machine) (a b c : BitVec 64) (value : BitVec 64) : Machine :=
  Quic.RISCV64.LinuxRAM.patchRAM
    (Quic.RISCV64.LinuxRAM.patchRAM
      (Quic.RISCV64.LinuxRAM.patchRAM s a ((value >>> 16).truncate 8))
      b ((value >>> 8).truncate 8)) c (value.truncate 8)

theorem output_memory_frame (s : Machine) (a b c value : BitVec 64) (index : Nat)
    (apartA : index ≠ a.toNat) (apartB : index ≠ b.toNat) (apartC : index ≠ c.toNat) :
    (outputMemory s a b c value).mem[index]? = s.mem[index]? := by
  unfold outputMemory
  rw [Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ apartC,
    Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ apartB,
    Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ apartA]

theorem output_memory_values (s : Machine) (a b c value : BitVec 64)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (outputMemory s a b c value).mem[a.toNat]? = some ((value >>> 16).truncate 8) ∧
    (outputMemory s a b c value).mem[b.toNat]? = some ((value >>> 8).truncate 8) ∧
    (outputMemory s a b c value).mem[c.toNat]? = some (value.truncate 8) := by
  have ab' : a.toNat ≠ b.toNat := fun h => ab (BitVec.eq_of_toNat_eq h)
  have ac' : a.toNat ≠ c.toNat := fun h => ac (BitVec.eq_of_toNat_eq h)
  have bc' : b.toNat ≠ c.toNat := fun h => bc (BitVec.eq_of_toNat_eq h)
  unfold outputMemory
  constructor
  · rw [Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ ac',
      Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ ab', Quic.RISCV64.LinuxRAM.patchRAM_at]
  constructor
  · rw [Quic.RISCV64.LinuxRAM.patchRAM_outside _ _ _ _ bc', Quic.RISCV64.LinuxRAM.patchRAM_at]
  · exact Quic.RISCV64.LinuxRAM.patchRAM_at _ _ _

/-- The three physical output bytes match the pinned EthLib reference. -/
theorem output_memory_reference (s : Machine) (a b c : BitVec 64) (value : UInt64)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let out := outputMemory s a b c value.toBitVec
    [(out.mem[a.toNat]?).getD 0, (out.mem[b.toNat]?).getD 0, (out.mem[c.toNat]?).getD 0] =
      (Quic.Put24.encode value).map UInt8.toBitVec := by
  obtain ⟨ha, hb, hc⟩ := output_memory_values s a b c value.toBitVec ab ac bc
  simp only [ha, hb, hc, Option.getD_some]
  exact (Quic.Put24.reference_bits value).symm

/-- Retire the compressed return from its mapped code bytes without placing
    a value constraint on the remainder of its fetch granule. -/
theorem retire_return_from_code (s : Machine)
    (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (pc target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (link : s.regs.get? .x1 = some target)
    (pcAligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : ReturnFetchGrant mapping s pc) (aligned : Sail.BitVec.access target 0 = 0#1)
    (stagedCompressed : (currentlyEnabled .Ext_Zca).run
      (put s .nextPC (pc + 2#64)) = .ok true (put s .nextPC (pc + 2#64)))
    (stagedLandingPads : (currentlyEnabled .Ext_Zicfilp).run
      (put s .nextPC (pc + 2#64)) = .ok false (put s .nextPC (pc + 2#64))) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .nextPC target) .PC target) := by
  exact retire_return s pc target atPC link
    (fetch_return_from_code s mapping pc atPC pcAligned compressed grant)
    compressed aligned stagedCompressed stagedLandingPads

theorem retire_return_profile (s : Machine)
    (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping) (pc target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (link : s.regs.get? .x1 = some target)
    (pcAligned : Sail.BitVec.access pc 0 = 0#1)
    (grant : ReturnFetchGrant mapping s pc) (aligned : Sail.BitVec.access target 0 = 0#1)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (supervisor : s.regs.get? .senvcfg = some 0#64)
    (machine : s.regs.get? .menvcfg = some 0#64)
    (privilege : s.regs.get? .cur_privilege = some .User) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 2#64)) .nextPC target) .PC target) := by
  exact retire_return_from_code s mapping pc target atPC link pcAligned
    (Quic.RISCV64.LinuxRAM.zca_enabled s misa) grant aligned
    (Quic.RISCV64.LinuxRAM.zca_after_nextPC s _ misa)
    (Quic.RISCV64.LinuxRAM.landing_pads_after_nextPC s _ misa supervisor machine privilege)

theorem return_register_frame (s : Machine) (pc target : BitVec 64) (reg : Register)
    (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (put (put (put s .nextPC (pc + 2#64)) .nextPC target) .PC target).regs.get? reg =
      s.regs.get? reg := by
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ _ _ _ notPC,
    Quic.RISCV64.LinuxRAM.read_put_other _ _ _ _ notNext,
    Quic.RISCV64.LinuxRAM.read_put_other _ _ _ _ notNext]

theorem return_memory_frame (s : Machine) (pc target : BitVec 64) :
    (put (put (put s .nextPC (pc + 2#64)) .nextPC target) .PC target).mem = s.mem := rfl

theorem retireSteps_append_one (n : Nat) (s t u : Machine)
    (hprefix : (retireSteps n).run s = .ok true t)
    (last : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run t = .ok true u) :
    (retireSteps (n + 1)).run s = .ok true u := by
  induction n generalizing s with
  | zero =>
    simp only [retireSteps, run_pure] at hprefix
    cases hprefix
    simp only [retireSteps, run_bind, last, ↓reduceIte, run_pure]
  | succ n ih =>
    simp only [retireSteps, run_bind] at hprefix ⊢
    cases h : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s with
    | error e state => simp [h] at hprefix
    | ok retired state =>
      cases retired with
      | false => simp [h] at hprefix
      | true =>
        simp only [h, ↓reduceIte] at hprefix ⊢
        exact ih state hprefix

/-- First two fetched instructions; the shift register and PC follow from the load. -/
theorem load_shift_prefix (s : Machine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pc pointer status : BitVec 64) (mode : SATPMode)
    (atPC : s.regs.get? .PC = some pc)
    (fetchLoad : (fetch ()).run s = .ok (.F_RVC 0x6110) s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (source : (rX_bits (r 10)).run (put s .nextPC (pc + 2#64)) =
      .ok pointer (put s .nextPC (pc + 2#64)))
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run
      (put s .nextPC (pc + 2#64)) = .ok (.Virtaddr pointer) (put s .nextPC (pc + 2#64)))
    (atStatus : (put s .nextPC (pc + 2#64)).regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (put s .nextPC (pc + 2#64)).regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run (put s .nextPC (pc + 2#64)) =
      .ok mode (put s .nextPC (pc + 2#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping (put s .nextPC (pc + 2#64)) pointer 8 (.Load .Data))
    (aligned : pointer.toNat % 8 = 0)
    (fetchShift : (fetch ()).run (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) =
      .ok (.F_Base 0x01065293) (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)))
    (landing : (currentlyEnabled .Ext_Zicfilp).run
      (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) =
      .ok false (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8))) :
    (retireSteps 2).run s = .ok true
      (afterShift16 s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) := by
  let value := Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8
  let first := afterLoad s pc value
  have load : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s = .ok true first :=
    retire_load s mapping pc pointer status mode atPC fetchLoad compressed source unmasked
      atStatus mp user translation ram aligned
  have firstPC : first.regs.get? .PC = some (pc + 2) := by
    exact Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have firstValue : first.regs.get? .x12 = some value := by
    change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2)) .x12 value) .PC (pc + 2)).regs.get? .x12 = some value
    rw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x12 _ (by decide)]
    exact Quic.RISCV64.LinuxRAM.read_put _ .x12 _
  have shift := retire_shift16 first (pc + 2) value firstPC firstValue fetchShift landing
  simp only [retireSteps, run_bind, load, shift, ↓reduceIte, run_pure]
  simp [afterShift16, first, value, BitVec.add_assoc]

theorem after_shift_pc (s : Machine) (pc value : BitVec 64) :
    (afterShift16 s pc value).regs.get? .PC = some (pc + 6) := by
  exact Quic.RISCV64.LinuxRAM.read_put _ .PC _

theorem after_shift_source (s : Machine) (pc value : BitVec 64) :
    (afterShift16 s pc value).regs.get? .x5 = some (value >>> 16) := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (afterLoad s pc value) .nextPC (pc + 6))
    .x5 (value >>> 16)) .PC (pc + 6)).regs.get? .x5 = _
  rw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x5 _ (by decide)]
  exact Quic.RISCV64.LinuxRAM.read_put _ .x5 _

theorem after_shift_destination (s : Machine) (pc value pointer : BitVec 64)
    (known : s.regs.get? .x11 = some pointer) :
    (afterShift16 s pc value).regs.get? .x11 = some pointer := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2))
        .x12 value) .PC (pc + 2)) .nextPC (pc + 6)) .x5 (value >>> 16))
      .PC (pc + 6)).regs.get? .x11 = some pointer
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x11 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .x5 .x11 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x11 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .x12 .x11 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide)]
  exact known

/-- The first store consumes the shift result and preserved destination
    register; only the actual fetch and ordinary-RAM grant are assumed. -/
theorem retire_first_store (s : Machine) (pc value pointer physical : BitVec 64)
    (destination : s.regs.get? .x11 = some pointer)
    (fetched : (fetch ()).run (afterShift16 s pc value) =
      .ok (.F_Base 0x00558023) (afterShift16 s pc value))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterShift16 s pc value) =
      .ok false (afterShift16 s pc value))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put (afterShift16 s pc value) .nextPC (pc + 10))
      (pointer + sign_extend (m := 64) (0 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run (afterShift16 s pc value) =
      .ok true (afterStore0 s pc value physical) := by
  let staged := put (afterShift16 s pc value) .nextPC (pc + 10)
  have ptr : staged.regs.get? .x11 = some pointer :=
    (Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide)).trans
      (after_shift_destination s pc value pointer destination)
  have src : staged.regs.get? .x5 = some (value >>> 16) :=
    (Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x5 _ (by decide)).trans
      (after_shift_source s pc value)
  have ptrRead : (rX_bits (r 11)).run staged = .ok pointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 pointer ptr]
  have srcRead : (rX_bits (r 5)).run staged = .ok (value >>> 16) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x5 _ src]
  have result := retire_store0 (afterShift16 s pc value) (pc + 6) pointer physical
    (value >>> 16) (after_shift_pc s pc value) fetched landing
    (by simpa [staged, BitVec.add_assoc] using ptrRead)
    (by simpa [staged, BitVec.add_assoc] using srcRead)
    (by simpa [staged, BitVec.add_assoc] using ram)
  simpa [afterStore0, BitVec.add_assoc] using result

/-- The platform's stable mapping transports a subsequent fetch grant across
    the actual first store and its surrounding retirement register writes. -/
theorem first_store_preserves_fetch
    {mapping : Quic.RISCV64.LinuxRAM.LinuxMapping} {footprint : Nat → Prop}
    {scope : BitVec 64 → Nat → MemoryAccessType mem_payload → Prop}
    (platform : Quic.RISCV64.LinuxRAM.StableOrdinaryRAM mapping footprint scope)
    (s : Machine) (pc value physical fetchPC : BitVec 64) (half high : BitVec 16)
    (separate : ¬ footprint physical.toNat)
    (wordScope : scope fetchPC 4 (.InstructionFetch ()))
    (lowScope : scope fetchPC 2 (.InstructionFetch ()))
    (upperScope : scope (fetchPC + 2#64) 2 (.InstructionFetch ()))
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping (afterShift16 s pc value) fetchPC half high) :
    Quic.RISCV64.LinuxRAM.FetchGranules mapping (afterStore0 s pc value physical) fetchPC half high := by
  have staged := Quic.RISCV64.LinuxRAM.fetchGranules_after_register platform
    (afterShift16 s pc value) .nextPC (pc + 10) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
    fetchPC half high wordScope lowScope upperScope grant
  exact Quic.RISCV64.LinuxRAM.fetchGranules_after_store_and_register platform
    (put (afterShift16 s pc value) .nextPC (pc + 10)) physical ((value >>> 16).truncate 8)
    .PC (pc + 10) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]) separate
    fetchPC half high wordScope lowScope upperScope staged

theorem after_shift16_loaded (s : Machine) (pc value : BitVec 64) :
    (afterShift16 s pc value).regs.get? .x12 = some value := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (afterLoad s pc value) .nextPC (pc + 6))
    .x5 (value >>> 16)) .PC (pc + 6)).regs.get? .x12 = some value
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x12 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .x5 .x12 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x12 _ (by decide)]
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2)) .x12 value) .PC (pc + 2)).regs.get? .x12 = some value
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x12 _ (by decide)]
  exact Quic.RISCV64.LinuxRAM.read_put _ .x12 _

theorem after_store0_source (s : Machine) (pc value physical : BitVec 64) :
    (afterStore0 s pc value physical).regs.get? .x12 = some value := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.patchRAM
    (Quic.RISCV64.LinuxRAM.put (afterShift16 s pc value) .nextPC (pc + 10))
    physical ((value >>> 16).truncate 8)) .PC (pc + 10)).regs.get? .x12 = some value
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x12 _ (by decide)]
  change (Quic.RISCV64.LinuxRAM.put (afterShift16 s pc value) .nextPC (pc + 10)).regs.get? .x12 = some value
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x12 _ (by decide)]
  exact after_shift16_loaded s pc value

theorem retire_second_shift (s : Machine) (pc value physical : BitVec 64)
    (fetched : (fetch ()).run (afterStore0 s pc value physical) =
      .ok (.F_Base 0x00865293) (afterStore0 s pc value physical))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterStore0 s pc value physical) =
      .ok false (afterStore0 s pc value physical)) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run (afterStore0 s pc value physical) =
      .ok true (afterShift8 s pc value physical) := by
  have atPC : (afterStore0 s pc value physical).regs.get? .PC = some (pc + 10) :=
    Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have result := retire_shift8 (afterStore0 s pc value physical) (pc + 10) value
    atPC (after_store0_source s pc value physical) fetched landing
  simpa [afterShift8, BitVec.add_assoc] using result

theorem four_instruction_prefix (s : Machine) (pc value physical : BitVec 64)
    (hprefix : (retireSteps 3).run s = .ok true (afterStore0 s pc value physical))
    (fetched : (fetch ()).run (afterStore0 s pc value physical) =
      .ok (.F_Base 0x00865293) (afterStore0 s pc value physical))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterStore0 s pc value physical) =
      .ok false (afterStore0 s pc value physical)) :
    (retireSteps 4).run s = .ok true (afterShift8 s pc value physical) := by
  exact retireSteps_append_one 3 s _ _ hprefix (retire_second_shift s pc value physical fetched landing)

theorem after_store0_destination (s : Machine) (pc value physical pointer : BitVec 64)
    (known : s.regs.get? .x11 = some pointer) :
    (afterStore0 s pc value physical).regs.get? .x11 = some pointer := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.patchRAM
    (Quic.RISCV64.LinuxRAM.put (afterShift16 s pc value) .nextPC (pc + 10))
    physical ((value >>> 16).truncate 8)) .PC (pc + 10)).regs.get? .x11 = some pointer
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x11 _ (by decide)]
  change (Quic.RISCV64.LinuxRAM.put (afterShift16 s pc value) .nextPC (pc + 10)).regs.get? .x11 = some pointer
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide)]
  exact after_shift_destination s pc value pointer known

theorem retire_second_store (s : Machine) (pc value pointer physical0 physical1 : BitVec 64)
    (destination : s.regs.get? .x11 = some pointer)
    (fetched : (fetch ()).run (afterShift8 s pc value physical0) =
      .ok (.F_Base 0x005580a3) (afterShift8 s pc value physical0))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterShift8 s pc value physical0) =
      .ok false (afterShift8 s pc value physical0))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put (afterShift8 s pc value physical0) .nextPC (pc + 18))
      (pointer + sign_extend (m := 64) (1 : BitVec 12)) physical1) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run (afterShift8 s pc value physical0) =
      .ok true (afterStore1 s pc value physical0 physical1) := by
  let before := afterShift8 s pc value physical0
  let staged := put before .nextPC (pc + 18)
  have ptr : staged.regs.get? .x11 = some pointer := by
    change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
        (afterStore0 s pc value physical0) .nextPC (pc + 14)) .x5 (value >>> 8))
        .PC (pc + 14)) .nextPC (pc + 18)).regs.get? .x11 = some pointer
    erw [Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide),
      Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x11 _ (by decide),
      Quic.RISCV64.LinuxRAM.read_put_other _ .x5 .x11 _ (by decide),
      Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide)]
    exact after_store0_destination s pc value physical0 pointer destination
  have src : staged.regs.get? .x5 = some (value >>> 8) := by
    change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
        (afterStore0 s pc value physical0) .nextPC (pc + 14)) .x5 (value >>> 8))
        .PC (pc + 14)) .nextPC (pc + 18)).regs.get? .x5 = _
    erw [Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x5 _ (by decide),
      Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x5 _ (by decide)]
    exact Quic.RISCV64.LinuxRAM.read_put _ .x5 _
  have ptrRead : (rX_bits (r 11)).run staged = .ok pointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 pointer ptr]
  have srcRead : (rX_bits (r 5)).run staged = .ok (value >>> 8) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x5 _ src]
  have atPC : before.regs.get? .PC = some (pc + 14) := Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have result := retire_store1 before (pc + 14) pointer physical1 (value >>> 8)
    atPC fetched landing (by simpa [staged, BitVec.add_assoc] using ptrRead)
    (by simpa [staged, BitVec.add_assoc] using srcRead) (by simpa [staged, BitVec.add_assoc] using ram)
  simpa [afterStore1, before, BitVec.add_assoc] using result

theorem five_instruction_prefix (s : Machine) (pc value pointer physical0 physical1 : BitVec 64)
    (hprefix : (retireSteps 4).run s = .ok true (afterShift8 s pc value physical0))
    (destination : s.regs.get? .x11 = some pointer)
    (fetched : (fetch ()).run (afterShift8 s pc value physical0) =
      .ok (.F_Base 0x005580a3) (afterShift8 s pc value physical0))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterShift8 s pc value physical0) =
      .ok false (afterShift8 s pc value physical0))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put (afterShift8 s pc value physical0) .nextPC (pc + 18))
      (pointer + sign_extend (m := 64) (1 : BitVec 12)) physical1) :
    (retireSteps 5).run s = .ok true (afterStore1 s pc value physical0 physical1) := by
  exact retireSteps_append_one 4 s _ _ hprefix
    (retire_second_store s pc value pointer physical0 physical1 destination fetched landing ram)

theorem after_shift8_register (s : Machine) (pc value physical : BitVec 64) (reg : Register)
    (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) (notX5 : reg ≠ .x5) :
    (afterShift8 s pc value physical).regs.get? reg = (afterStore0 s pc value physical).regs.get? reg := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (afterStore0 s pc value physical) .nextPC (pc + 14))
    .x5 (value >>> 8)) .PC (pc + 14)).regs.get? reg = _
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC reg _ notPC,
    Quic.RISCV64.LinuxRAM.read_put_other _ .x5 reg _ notX5,
    Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC reg _ notNext]

theorem after_store1_register (s : Machine) (pc value physical0 physical1 : BitVec 64)
    (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (afterStore1 s pc value physical0 physical1).regs.get? reg =
      (afterShift8 s pc value physical0).regs.get? reg := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.patchRAM
    (Quic.RISCV64.LinuxRAM.put (afterShift8 s pc value physical0) .nextPC (pc + 18))
    physical1 ((value >>> 8).truncate 8)) .PC (pc + 18)).regs.get? reg = _
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC reg _ notPC]
  change (Quic.RISCV64.LinuxRAM.put (afterShift8 s pc value physical0) .nextPC (pc + 18)).regs.get? reg = _
  exact Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC reg _ notNext

theorem retire_third_store (s : Machine) (pc value pointer physical0 physical1 physical2 : BitVec 64)
    (destination : s.regs.get? .x11 = some pointer)
    (fetched : (fetch ()).run (afterStore1 s pc value physical0 physical1) =
      .ok (.F_Base 0x00c58123) (afterStore1 s pc value physical0 physical1))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterStore1 s pc value physical0 physical1) =
      .ok false (afterStore1 s pc value physical0 physical1))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put (afterStore1 s pc value physical0 physical1) .nextPC (pc + 22))
      (pointer + sign_extend (m := 64) (2 : BitVec 12)) physical2) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run (afterStore1 s pc value physical0 physical1) =
      .ok true (afterStore2 s pc value physical0 physical1 physical2) := by
  let before := afterStore1 s pc value physical0 physical1
  let staged := put before .nextPC (pc + 22)
  have ptr : staged.regs.get? .x11 = some pointer := by
    change (Quic.RISCV64.LinuxRAM.put before .nextPC (pc + 22)).regs.get? .x11 = _
    erw [Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x11 _ (by decide)]
    rw [after_store1_register _ _ _ _ _ .x11 (by decide) (by decide),
      after_shift8_register _ _ _ _ .x11 (by decide) (by decide) (by decide)]
    exact after_store0_destination s pc value physical0 pointer destination
  have src : staged.regs.get? .x12 = some value := by
    change (Quic.RISCV64.LinuxRAM.put before .nextPC (pc + 22)).regs.get? .x12 = _
    erw [Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x12 _ (by decide)]
    rw [after_store1_register _ _ _ _ _ .x12 (by decide) (by decide),
      after_shift8_register _ _ _ _ .x12 (by decide) (by decide) (by decide)]
    exact after_store0_source s pc value physical0
  have ptrRead : (rX_bits (r 11)).run staged = .ok pointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 pointer ptr]
  have srcRead : (rX_bits (r 12)).run staged = .ok value staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x12 _ src]
  have atPC : before.regs.get? .PC = some (pc + 18) := Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have result := retire_store2 before (pc + 18) pointer physical2 value
    atPC fetched landing (by simpa [staged, BitVec.add_assoc] using ptrRead)
    (by simpa [staged, BitVec.add_assoc] using srcRead) (by simpa [staged, BitVec.add_assoc] using ram)
  simpa [afterStore2, before, BitVec.add_assoc] using result

theorem six_instruction_prefix (s : Machine) (pc value pointer physical0 physical1 physical2 : BitVec 64)
    (hprefix : (retireSteps 5).run s = .ok true (afterStore1 s pc value physical0 physical1))
    (destination : s.regs.get? .x11 = some pointer)
    (fetched : (fetch ()).run (afterStore1 s pc value physical0 physical1) =
      .ok (.F_Base 0x00c58123) (afterStore1 s pc value physical0 physical1))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterStore1 s pc value physical0 physical1) =
      .ok false (afterStore1 s pc value physical0 physical1))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put (afterStore1 s pc value physical0 physical1) .nextPC (pc + 22))
      (pointer + sign_extend (m := 64) (2 : BitVec 12)) physical2) :
    (retireSteps 6).run s = .ok true (afterStore2 s pc value physical0 physical1 physical2) := by
  exact retireSteps_append_one 5 s _ _ hprefix
    (retire_third_store s pc value pointer physical0 physical1 physical2 destination fetched landing ram)

theorem seven_instruction_prefix (s : Machine) (pc value physical0 physical1 physical2 : BitVec 64)
    (hprefix : (retireSteps 6).run s = .ok true (afterStore2 s pc value physical0 physical1 physical2))
    (fetched : (fetch ()).run (afterStore2 s pc value physical0 physical1 physical2) =
      .ok (.F_RVC 0x4501) (afterStore2 s pc value physical0 physical1 physical2))
    (compressed : (currentlyEnabled .Ext_Zca).run (afterStore2 s pc value physical0 physical1 physical2) =
      .ok true (afterStore2 s pc value physical0 physical1 physical2)) :
    (retireSteps 7).run s = .ok true (afterZero s pc value physical0 physical1 physical2) := by
  have atPC : (afterStore2 s pc value physical0 physical1 physical2).regs.get? .PC = some (pc + 22) :=
    Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have result := retire_zero (afterStore2 s pc value physical0 physical1 physical2) (pc + 22)
    atPC fetched compressed
  apply retireSteps_append_one 6 s _ _ hprefix
  simpa [afterZero, BitVec.add_assoc] using result

theorem eight_instruction_prefix (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64)
    (hprefix : (retireSteps 7).run s = .ok true (afterZero s pc value physical0 physical1 physical2))
    (link : (afterZero s pc value physical0 physical1 physical2).regs.get? .x1 = some target)
    (fetched : (fetch ()).run (afterZero s pc value physical0 physical1 physical2) =
      .ok (.F_RVC 0x8082) (afterZero s pc value physical0 physical1 physical2))
    (compressed : (currentlyEnabled .Ext_Zca).run (afterZero s pc value physical0 physical1 physical2) =
      .ok true (afterZero s pc value physical0 physical1 physical2))
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (stagedCompressed : (currentlyEnabled .Ext_Zca).run
      (put (afterZero s pc value physical0 physical1 physical2) .nextPC (pc + 26)) =
      .ok true (put (afterZero s pc value physical0 physical1 physical2) .nextPC (pc + 26)))
    (stagedLanding : (currentlyEnabled .Ext_Zicfilp).run
      (put (afterZero s pc value physical0 physical1 physical2) .nextPC (pc + 26)) =
      .ok false (put (afterZero s pc value physical0 physical1 physical2) .nextPC (pc + 26))) :
    (retireSteps 8).run s = .ok true (afterReturn s pc value physical0 physical1 physical2 target) := by
  have atPC : (afterZero s pc value physical0 physical1 physical2).regs.get? .PC = some (pc + 24) :=
    Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have result := retire_return (afterZero s pc value physical0 physical1 physical2) (pc + 24) target
    atPC link fetched compressed aligned
    (by simpa [BitVec.add_assoc] using stagedCompressed)
    (by simpa [BitVec.add_assoc] using stagedLanding)
  apply retireSteps_append_one 7 s _ _ hprefix
  simpa [afterReturn, BitVec.add_assoc] using result

theorem after_return_memory (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64) :
    (afterReturn s pc value physical0 physical1 physical2 target).mem =
      (outputMemory s physical0 physical1 physical2 value).mem := rfl

theorem after_zero_link (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64)
    (link : s.regs.get? .x1 = some target) :
    (afterZero s pc value physical0 physical1 physical2).regs.get? .x1 = some target := by
  have other (m : Machine) (r q : Register) (v : RegisterType r) (neq : q ≠ r) :
      (put m r v).regs.get? q = m.regs.get? q :=
    Quic.RISCV64.LinuxRAM.read_put_other m r q v neq
  simpa [afterZero, afterStore2, afterStore1, afterShift8, afterStore0,
    afterShift16, afterLoad, other, Quic.RISCV64.LinuxRAM.patchRAM] using link

theorem after_return_register_frame (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64)
    (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC)
    (notX5 : reg ≠ .x5) (notX10 : reg ≠ .x10) (notX12 : reg ≠ .x12) :
    (afterReturn s pc value physical0 physical1 physical2 target).regs.get? reg = s.regs.get? reg := by
  have other (m : Machine) (r q : Register) (v : RegisterType r) (neq : q ≠ r) :
      (put m r v).regs.get? q = m.regs.get? q :=
    Quic.RISCV64.LinuxRAM.read_put_other m r q v neq
  simp [afterReturn, afterZero, afterStore2, afterStore1, afterShift8, afterStore0,
    afterShift16, afterLoad, other, Quic.RISCV64.LinuxRAM.patchRAM,
    notPC, notNext, notX5, notX10, notX12]

theorem protected_after_load (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64)  :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterLoad s pc value) := by
  exact Quic.RISCV64.LinuxRAM.frame_three_registers footprint (s)
      .nextPC (pc + 2) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x12 (value) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 2) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])

theorem protected_after_shift16 (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64)  :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterShift16 s pc value) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_load footprint s pc value)
    (Quic.RISCV64.LinuxRAM.frame_three_registers footprint (afterLoad s pc value)
      .nextPC (pc + 6) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x5 (value >>> 16) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 6) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_store0 (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64) (physical : BitVec 64) (sep : ¬ footprint physical.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterStore0 s pc value physical) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_shift16 footprint s pc value)
    (Quic.RISCV64.LinuxRAM.frame_register_store_register footprint (afterShift16 s pc value)
      .nextPC (pc + 10) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      physical ((value >>> 16).truncate 8) sep .PC (pc + 10)
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_shift8 (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64) (physical : BitVec 64) (sep : ¬ footprint physical.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterShift8 s pc value physical) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_store0 footprint s pc value physical sep)
    (Quic.RISCV64.LinuxRAM.frame_three_registers footprint (afterStore0 s pc value physical)
      .nextPC (pc + 14) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x5 (value >>> 8) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 14) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_store1 (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64) (physical0 : BitVec 64) (physical1 : BitVec 64) (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterStore1 s pc value physical0 physical1) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_shift8 footprint s pc value physical0 sep0)
    (Quic.RISCV64.LinuxRAM.frame_register_store_register footprint (afterShift8 s pc value physical0)
      .nextPC (pc + 18) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      physical1 ((value >>> 8).truncate 8) sep1 .PC (pc + 18)
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_store2 (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64) (physical0 : BitVec 64) (physical1 : BitVec 64) (physical2 : BitVec 64) (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat) (sep2 : ¬ footprint physical2.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterStore2 s pc value physical0 physical1 physical2) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_store1 footprint s pc value physical0 physical1 sep0 sep1)
    (Quic.RISCV64.LinuxRAM.frame_register_store_register footprint (afterStore1 s pc value physical0 physical1)
      .nextPC (pc + 22) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      physical2 (value.truncate 8) sep2 .PC (pc + 22)
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

/-- Initial ordinary-write grants are transported to each store's staged
    state by the same explicit platform contract and physical separation. -/
theorem write_grant_at_stage
    {mapping : Quic.RISCV64.LinuxRAM.LinuxMapping} {footprint : Nat → Prop}
    {scope : BitVec 64 → Nat → MemoryAccessType mem_payload → Prop}
    (platform : Quic.RISCV64.LinuxRAM.StableOrdinaryRAM mapping footprint scope)
    (initial stage : Machine) (address physical nextPC : BitVec 64)
    (frame : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint initial stage)
    (grant : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite initial address physical) :
    Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put stage .nextPC nextPC) address physical := by
  have staged := Quic.RISCV64.LinuxRAM.frame_trans frame
    (Quic.RISCV64.LinuxRAM.frame_put footprint stage .nextPC nextPC
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
  exact platform.transportWrite initial _ address physical staged.1 staged.2 grant

theorem protected_after_zero (footprint : Nat → Prop) (s : Machine)
    (pc value physical0 physical1 physical2 : BitVec 64)
    (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat)
    (sep2 : ¬ footprint physical2.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s
      (afterZero s pc value physical0 physical1 physical2) := by
  constructor
  · intro reg keep
    have other (m : Machine) (r q : Register) (v : RegisterType r) (neq : q ≠ r) :
        (put m r v).regs.get? q = m.regs.get? q :=
      Quic.RISCV64.LinuxRAM.read_put_other m r q v neq
    have notPC : reg ≠ .PC := by intro h; apply keep; simp [Quic.RISCV64.LinuxRAM.ScratchRegister, h]
    have notNext : reg ≠ .nextPC := by intro h; apply keep; simp [Quic.RISCV64.LinuxRAM.ScratchRegister, h]
    have notX5 : reg ≠ .x5 := by intro h; apply keep; simp [Quic.RISCV64.LinuxRAM.ScratchRegister, h]
    have notX10 : reg ≠ .x10 := by intro h; apply keep; simp [Quic.RISCV64.LinuxRAM.ScratchRegister, h]
    have notX12 : reg ≠ .x12 := by intro h; apply keep; simp [Quic.RISCV64.LinuxRAM.ScratchRegister, h]
    simp [afterZero, afterStore2, afterStore1, afterShift8, afterStore0, afterShift16,
      afterLoad, other, Quic.RISCV64.LinuxRAM.patchRAM, notPC, notNext, notX5, notX10, notX12]
  · intro index member
    change s.mem[index]? = (outputMemory s physical0 physical1 physical2 value).mem[index]?
    symm
    exact output_memory_frame s physical0 physical1 physical2 value index
      (by intro h; exact sep0 (h ▸ member))
      (by intro h; exact sep1 (h ▸ member))
      (by intro h; exact sep2 (h ▸ member))

/-- The return fetch follows from the entry grant and preserved platform
    footprint; the upper two bytes of its fetch granule remain arbitrary. -/
theorem return_fetch_from_entry
    {mapping : Quic.RISCV64.LinuxRAM.LinuxMapping} {footprint : Nat → Prop}
    {scope : BitVec 64 → Nat → MemoryAccessType mem_payload → Prop}
    (platform : Quic.RISCV64.LinuxRAM.StableOrdinaryRAM mapping footprint scope)
    (s : Machine) (pc value physical0 physical1 physical2 : BitVec 64) (high : BitVec 16)
    (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat)
    (sep2 : ¬ footprint physical2.toNat)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (aligned : Sail.BitVec.access (pc + 24) 0 = 0#1)
    (wordScope : scope (pc + 24) 4 (.InstructionFetch ()))
    (lowScope : scope (pc + 24) 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 24 + 2) 2 (.InstructionFetch ()))
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s (pc + 24) 0x8082 high) :
    (fetch ()).run (afterZero s pc value physical0 physical1 physical2) =
      .ok (.F_RVC 0x8082) (afterZero s pc value physical0 physical1 physical2) := by
  have frame := protected_after_zero footprint s pc value physical0 physical1 physical2 sep0 sep1 sep2
  have next := Quic.RISCV64.LinuxRAM.fetchGranules_of_frame platform frame (pc + 24) 0x8082 high
    wordScope lowScope upperScope grant
  have atPC : (afterZero s pc value physical0 physical1 physical2).regs.get? .PC = some (pc + 24) :=
    Quic.RISCV64.LinuxRAM.read_put _ .PC _
  have compressed := Quic.RISCV64.LinuxRAM.zca_of_frame frame misa
  have fetched := Quic.RISCV64.LinuxRAM.fetch_from_mapping (pc + 24) 0x8082 high atPC aligned compressed next
  simpa [isRVC] using fetched

theorem return_from_entry_grants
    {mapping : Quic.RISCV64.LinuxRAM.LinuxMapping} {footprint : Nat → Prop}
    {scope : BitVec 64 → Nat → MemoryAccessType mem_payload → Prop}
    (platform : Quic.RISCV64.LinuxRAM.StableOrdinaryRAM mapping footprint scope)
    (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64) (high : BitVec 16)
    (hprefix : (retireSteps 7).run s = .ok true (afterZero s pc value physical0 physical1 physical2))
    (link : s.regs.get? .x1 = some target) (targetAligned : Sail.BitVec.access target 0 = 0#1)
    (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat)
    (sep2 : ¬ footprint physical2.toNat)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (supervisor : s.regs.get? .senvcfg = some 0#64) (machine : s.regs.get? .menvcfg = some 0#64)
    (privilege : s.regs.get? .cur_privilege = some .User)
    (aligned : Sail.BitVec.access (pc + 24) 0 = 0#1)
    (wordScope : scope (pc + 24) 4 (.InstructionFetch ()))
    (lowScope : scope (pc + 24) 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 24 + 2) 2 (.InstructionFetch ()))
    (grant : Quic.RISCV64.LinuxRAM.FetchGranules mapping s (pc + 24) 0x8082 high) :
    (retireSteps 8).run s = .ok true (afterReturn s pc value physical0 physical1 physical2 target) := by
  have frame := protected_after_zero footprint s pc value physical0 physical1 physical2 sep0 sep1 sep2
  have stagedFrame := Quic.RISCV64.LinuxRAM.frame_trans frame
    (Quic.RISCV64.LinuxRAM.frame_put footprint (afterZero s pc value physical0 physical1 physical2)
      .nextPC (pc + 26) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
  exact eight_instruction_prefix s pc value physical0 physical1 physical2 target hprefix
    (after_zero_link s pc value physical0 physical1 physical2 target link)
    (return_fetch_from_entry platform s pc value physical0 physical1 physical2 high sep0 sep1 sep2
      misa aligned wordScope lowScope upperScope grant)
    (Quic.RISCV64.LinuxRAM.zca_of_frame frame misa) targetAligned
    (Quic.RISCV64.LinuxRAM.zca_of_frame stagedFrame misa)
    (Quic.RISCV64.LinuxRAM.landing_disabled_of_frame stagedFrame misa supervisor machine privilege)

theorem after_return_pc (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64) :
    (afterReturn s pc value physical0 physical1 physical2 target).regs.get? .PC = some target :=
  Quic.RISCV64.LinuxRAM.read_put _ .PC _

theorem after_return_status (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64) :
    (afterReturn s pc value physical0 physical1 physical2 target).regs.get? .x10 = some 0 := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (afterZero s pc value physical0 physical1 physical2)
      .nextPC (pc + 26)) .nextPC target) .PC target).regs.get? .x10 = some 0
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x10 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x10 _ (by decide),
    Quic.RISCV64.LinuxRAM.read_put_other _ .nextPC .x10 _ (by decide)]
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (afterStore2 s pc value physical0 physical1 physical2)
      .nextPC (pc + 24)) .x10 0) .PC (pc + 24)).regs.get? .x10 = some 0
  erw [Quic.RISCV64.LinuxRAM.read_put_other _ .PC .x10 _ (by decide)]
  exact Quic.RISCV64.LinuxRAM.read_put _ .x10 _

theorem after_return_reference (s : Machine) (pc physical0 physical1 physical2 target : BitVec 64)
    (value : UInt64) (ab : physical0 ≠ physical1) (ac : physical0 ≠ physical2)
    (bc : physical1 ≠ physical2) :
    let out := afterReturn s pc value.toBitVec physical0 physical1 physical2 target
    [(out.mem[physical0.toNat]?).getD 0, (out.mem[physical1.toNat]?).getD 0,
      (out.mem[physical2.toNat]?).getD 0] = (Quic.Put24.encode value).map UInt8.toBitVec := by
  dsimp only
  rw [after_return_memory]
  exact output_memory_reference s physical0 physical1 physical2 value ab ac bc

theorem after_return_frame (s : Machine) (pc value physical0 physical1 physical2 target : BitVec 64)
    (index : Nat) (ha : index ≠ physical0.toNat) (hb : index ≠ physical1.toNat)
    (hc : index ≠ physical2.toNat) :
    (afterReturn s pc value physical0 physical1 physical2 target).mem[index]? = s.mem[index]? := by
  rw [after_return_memory]
  exact output_memory_frame s physical0 physical1 physical2 value index ha hb hc

/-- Extend the established load/shift prefix by the first concrete store. -/
theorem three_instruction_prefix (s : Machine) (pc value pointer physical : BitVec 64)
    (hprefix : (retireSteps 2).run s = .ok true (afterShift16 s pc value))
    (destination : s.regs.get? .x11 = some pointer)
    (fetched : (fetch ()).run (afterShift16 s pc value) =
      .ok (.F_Base 0x00558023) (afterShift16 s pc value))
    (landing : (currentlyEnabled .Ext_Zicfilp).run (afterShift16 s pc value) =
      .ok false (afterShift16 s pc value))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite
      (put (afterShift16 s pc value) .nextPC (pc + 10))
      (pointer + sign_extend (m := 64) (0 : BitVec 12)) physical) :
    (retireSteps 3).run s = .ok true (afterStore0 s pc value physical) := by
  exact retireSteps_append_one 2 s _ _ hprefix
    (retire_first_store s pc value pointer physical destination fetched landing ram)

/-- Composition only: the individual site grants and register premises still
    need to be derived for reachable states before this gives an entry theorem. -/
theorem retire_eight (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Machine)
    (h0 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s0 = .ok true s1)
    (h1 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s1 = .ok true s2)
    (h2 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s2 = .ok true s3)
    (h3 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s3 = .ok true s4)
    (h4 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s4 = .ok true s5)
    (h5 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s5 = .ok true s6)
    (h6 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s6 = .ok true s7)
    (h7 : (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s7 = .ok true s8) :
    (retireSteps 8).run s0 = .ok true s8 := by
  simp only [retireSteps, run_bind, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, run_pure]

end Quic.Put24.RISCV64
