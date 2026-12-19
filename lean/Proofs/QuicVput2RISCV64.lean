import Models.QuicVput2RISCV64
import Requirements.QuicVput2RISCV64Entry
import Proofs.QuicVput2RISCV64Decode
import LeanRV64D.Fetch
import Proofs.RISCV64LinuxRAM
import Proofs.RISCV64StableRAM
import Proofs.QuicVput2Reference

noncomputable section
namespace Quic.Vput2.RISCV64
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
    (execute_SHIFTIOP 8 (r 12) (r 13) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x13 (v >>> 8)) := by
  have read : (rX_bits (r 12)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem ori_selector (s : Machine) (v : BitVec 64) (known : s.regs.get? .x13 = some v) :
    (execute_ITYPE 64 (r 13) (r 13) .ORI).run s =
      .ok (.Retire_Success ()) (put s .x13 (v ||| 64#64)) := by
  have read : (rX_bits (r 13)).run s = .ok v s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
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

theorem dispatch_shift8 : executeSite (.SHIFTIOP (8, r 12, r 13, .SRLI)) =
    execute_SHIFTIOP 8 (r 12) (r 13) .SRLI := rfl

theorem dispatch_ori : executeSite (.ITYPE (64, r 13, r 13, .ORI)) =
    execute_ITYPE 64 (r 13) (r 13) .ORI := rfl

theorem dispatch_store0 : executeSite (.STORE (0, r 13, r 11, 1)) =
    execute_STORE 0 (r 13) (r 11) 1 := rfl

theorem dispatch_store1 : executeSite (.STORE (1, r 12, r 11, 1)) =
    execute_STORE 1 (r 12) (r 11) 1 := rfl

theorem dispatch_zero : executeSite (.C_LI (0, r 10)) =
    execute_ITYPE 0 (r 0) (r 10) .ADDI := rfl

theorem dispatch_return : executeSite (.C_JR (r 1)) =
    execute_JALR 0 (r 1) (r 0) := rfl


theorem retire_ori (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (input : s.regs.get? .x13 = some value)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x0406e693) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x13 (value ||| 64#64)) .PC (pc + 4#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 4#64)
  have source : staged.regs.get? .x13 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x13 _ (by decide)).trans input
  have effect : (executeSite (.ITYPE (64, r 13, r 13, .ORI))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (value ||| 64#64)) := by
    rw [dispatch_ori]
    exact ori_selector staged value source
  have next : (put staged .x13 (value ||| 64#64)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x13 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x0406e693 _ pc (pc + 4#64) atPC
    fetched (decode_ori s landingPads) effect next

theorem retire_shift8 (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (input : s.regs.get? .x12 = some value)
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00865693) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (put (put s .nextPC (pc + 4#64)) .x13 (value >>> 8)) .PC (pc + 4#64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 4#64)
  have source : staged.regs.get? .x12 = some value :=
    (Quic.RISCV64.LinuxRAM.read_put_other s .nextPC .x12 _ (by decide)).trans input
  have effect : (executeSite (.SHIFTIOP (8, r 12, r 13, .SRLI))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (value >>> 8)) := by
    rw [dispatch_shift8]
    exact shift8 staged value source
  have next : (put staged .x13 (value >>> 8)).regs.get? .nextPC = some (pc + 4#64) :=
    (Quic.RISCV64.LinuxRAM.read_put_other staged .x13 .nextPC _ (by decide)).trans
      (Quic.RISCV64.LinuxRAM.read_put s .nextPC _)
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00865693 _ pc (pc + 4#64) atPC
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
    (fetched : (fetch ()).run s = .ok (.F_Base 0x00d58023) s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (pointerRead : (rX_bits (r 11)).run (put s .nextPC (pc + 4#64)) =
      .ok pointer (put s .nextPC (pc + 4#64)))
    (sourceRead : (rX_bits (r 13)).run (put s .nextPC (pc + 4#64)) =
      .ok data (put s .nextPC (pc + 4#64)))
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put s .nextPC (pc + 4#64))
      (pointer + sign_extend (m := 64) (0 : BitVec 12)) physical) :
    (Quic.RISCV64.LinuxRAM.retireFetched executeSite).run s =
      .ok true (put (Quic.RISCV64.LinuxRAM.patchRAM (put s .nextPC (pc + 4#64))
        physical (data.truncate 8)) .PC (pc + 4#64)) := by
  let staged := put s .nextPC (pc + 4#64)
  have effect : (executeSite (.STORE (0, r 13, r 11, 1))).run staged =
      .ok (.Retire_Success ()) (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)) := by
    rw [dispatch_store0]
    exact store_mapped staged pointer physical data 0 13 pointerRead sourceRead ram
  have next : (Quic.RISCV64.LinuxRAM.patchRAM staged physical (data.truncate 8)).regs.get? .nextPC =
      some (pc + 4#64) := Quic.RISCV64.LinuxRAM.read_put s .nextPC _
  exact Quic.RISCV64.LinuxRAM.retire_base executeSite 0x00d58023 _ pc (pc + 4#64) atPC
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


theorem protected_after_load (footprint : Nat → Prop) (s : Machine) (pc : BitVec 64) (value : BitVec 64)  :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterLoad s pc value) := by
  exact Quic.RISCV64.LinuxRAM.frame_three_registers footprint (s)
      .nextPC (pc + 2) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x12 (value) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 2) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])

theorem protected_after_shift8 (footprint : Nat → Prop) (s : Machine) (pc value : BitVec 64) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterShift8 s pc value) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_load footprint s pc value)
    (Quic.RISCV64.LinuxRAM.frame_three_registers footprint (afterLoad s pc value)
      .nextPC (pc + 6) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x13 (value >>> 8) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 6) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_ori (footprint : Nat → Prop) (s : Machine) (pc value : BitVec 64) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterOri s pc value) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_shift8 footprint s pc value)
    (Quic.RISCV64.LinuxRAM.frame_three_registers footprint (afterShift8 s pc value)
      .nextPC (pc + 10) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x13 ((value >>> 8) ||| 64#64) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 10) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_store0 (footprint : Nat → Prop) (s : Machine) (pc value physical : BitVec 64)
    (sep : ¬ footprint physical.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterStore0 s pc value physical) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_ori footprint s pc value)
    (Quic.RISCV64.LinuxRAM.frame_register_store_register footprint (afterOri s pc value)
      .nextPC (pc + 14) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      physical (((value >>> 8).truncate 8) ||| 64#8) sep .PC (pc + 14)
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_store1 (footprint : Nat → Prop) (s : Machine) (pc value physical0 physical1 : BitVec 64)
    (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterStore1 s pc value physical0 physical1) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_store0 footprint s pc value physical0 sep0)
    (Quic.RISCV64.LinuxRAM.frame_register_store_register footprint (afterStore0 s pc value physical0)
      .nextPC (pc + 18) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      physical1 (value.truncate 8) sep1 .PC (pc + 18)
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem protected_after_zero (footprint : Nat → Prop) (s : Machine) (pc value physical0 physical1 : BitVec 64)
    (sep0 : ¬ footprint physical0.toNat) (sep1 : ¬ footprint physical1.toNat) :
    Quic.RISCV64.LinuxRAM.ProtectedFrame footprint s (afterZero s pc value physical0 physical1) := by
  exact Quic.RISCV64.LinuxRAM.frame_trans (protected_after_store1 footprint s pc value physical0 physical1 sep0 sep1)
    (Quic.RISCV64.LinuxRAM.frame_three_registers footprint (afterStore1 s pc value physical0 physical1)
      .nextPC (pc + 20) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .x10 0 (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister])
      .PC (pc + 20) (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))

theorem write_grant_at_stage
    {mapping : Quic.RISCV64.LinuxRAM.LinuxMapping} {footprint : Nat → Prop}
    {scope : BitVec 64 → Nat → MemoryAccessType mem_payload → Prop}
    (initial stage : Machine) (platform : Quic.RISCV64.LinuxRAM.StableOrdinaryRAM initial mapping footprint scope)
    (address physical nextPC : BitVec 64)
    (frame : Quic.RISCV64.LinuxRAM.ProtectedFrame footprint initial stage)
    (grant : Quic.RISCV64.LinuxRAM.OrdinaryByteWrite initial address physical) :
    Quic.RISCV64.LinuxRAM.OrdinaryByteWrite (put stage .nextPC nextPC) address physical := by
  have staged := Quic.RISCV64.LinuxRAM.frame_trans frame
    (Quic.RISCV64.LinuxRAM.frame_put footprint stage .nextPC nextPC
      (by simp [Quic.RISCV64.LinuxRAM.ScratchRegister]))
  exact platform.transportWrite initial _ address physical staged.1 staged.2 grant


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
      .ok (.F_Base 0x00865693) (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)))
    (landing : (currentlyEnabled .Ext_Zicfilp).run
      (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) =
      .ok false (afterLoad s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8))) :
    (retireSteps 2).run s = .ok true
      (afterShift8 s pc (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) := by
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
  have shift := retire_shift8 first (pc + 2) value firstPC firstValue fetchShift landing
  simp only [retireSteps, run_bind, load, shift, ↓reduceIte, run_pure]
  simp [afterShift8, first, value, BitVec.add_assoc]


open Quic.Vput2.RISCV64Entry Quic.RISCV64.LinuxRAM

private theorem runInput (s : Machine) (input : Address) (known : s.regs.get? .x10 = some input) :
    (rX_bits (.Regidx 10)).run s = .ok input s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 input known]

theorem first_steps {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 target
      firstHigh lastHigh status mode) :
    (retireSteps 1).run s = .ok true (afterLoad s pc (mappedBytes mapping input 8)) ∧
    (retireSteps 2).run s = .ok true (afterShift8 s pc (mappedBytes mapping input 8)) := by
  let value := mappedBytes mapping input 8
  let staged := Quic.Vput2.RISCV64.put s .nextPC (pc + 2)
  have stageFrame : ProtectedFrame footprint s staged :=
    frame_put footprint s .nextPC (pc + 2) (by simp [ScratchRegister])
  have stageInput : staged.regs.get? .x10 = some input :=
    (read_put_other s .nextPC .x10 _ (by decide)).trans h.inputReg
  have stageStatus : staged.regs.get? .mstatus = some status :=
    (read_put_other s .nextPC .mstatus _ (by decide)).trans h.statusReg
  have stageUser : staged.regs.get? .cur_privilege = some .User :=
    (read_put_other s .nextPC .cur_privilege _ (by decide)).trans h.privilege
  have fetch0 := fetch_from_initial_frame h.platform (frame_refl footprint s) pc 0x6110 firstHigh
    (h.codeScope pc (by simp)).1
    (h.codeScope pc (by simp)).2.1
    (h.codeScope pc (by simp)).2.2 h.fetch0 h.misa h.pcReg h.aligned0
  have frame1 := protected_after_load footprint s pc value
  have pc1 : (afterLoad s pc value).regs.get? .PC = some (pc + 2) := read_put _ .PC _
  have fetch1 := fetch_from_initial_frame h.platform frame1 (pc + 2) 0x5693 0x0086
    (h.codeScope (pc + 2) (by simp)).1
    (h.codeScope (pc + 2) (by simp)).2.1
    (h.codeScope (pc + 2) (by simp)).2.2 h.fetch2 h.misa pc1 h.aligned2
  have landing := landing_disabled_of_frame frame1 h.misa h.supervisor h.machine h.privilege
  constructor
  · have result := retire_load s mapping pc input status mode h.pcReg
      (by simpa [isRVC] using fetch0) (zca_enabled s h.misa)
      (runInput staged input stageInput)
      (h.platform.transformLoad s staged input stageFrame.1 h.unmasked)
      stageStatus h.mp stageUser
      (h.platform.userMode s staged mode stageFrame.1 h.modeGrant)
      (h.platform.transport s staged input 8 (.Load .Data) stageFrame.1 stageFrame.2 h.inputScope h.read)
      h.inputAligned
    simp only [retireSteps, Quic.RISCV64.LinuxRAM.run_bind, result, ↓reduceIte, Quic.RISCV64.LinuxRAM.run_pure]
    rfl
  ·
    apply load_shift_prefix s mapping pc input status mode h.pcReg
      (by simpa [isRVC] using fetch0) (zca_enabled s h.misa)
      (runInput staged input stageInput)
      (h.platform.transformLoad s staged input stageFrame.1 h.unmasked)
      stageStatus h.mp stageUser
      (h.platform.userMode s staged mode stageFrame.1 h.modeGrant)
      (h.platform.transport s staged input 8 (.Load .Data) stageFrame.1 stageFrame.2 h.inputScope h.read)
      h.inputAligned (by simpa [isRVC, value] using fetch1)
      (by simpa [value] using landing)



theorem shift_value (s : Machine) (pc value : BitVec 64) :
    (afterShift8 s pc value).regs.get? .x13 = some (value >>> 8) := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (afterLoad s pc value) .nextPC (pc + 6)) .x13 (value >>> 8)) .PC (pc + 6)).regs.get? .x13 = _
  rw [read_put_other _ .PC .x13 _ (by decide)]
  exact read_put _ .x13 _

theorem ori_value (s : Machine) (pc value : BitVec 64) :
    (afterOri s pc value).regs.get? .x13 = some ((value >>> 8) ||| 64#64) := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (afterShift8 s pc value) .nextPC (pc + 10)) .x13 ((value >>> 8) ||| 64#64)) .PC (pc + 10)).regs.get? .x13 = _
  rw [read_put_other _ .PC .x13 _ (by decide)]
  exact read_put _ .x13 _

theorem destination_after_ori (s : Machine) (pc value pointer : BitVec 64)
    (known : s.regs.get? .x11 = some pointer) :
    (afterOri s pc value).regs.get? .x11 = some pointer := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 2))
      .x12 value) .PC (pc + 2)) .nextPC (pc + 6)) .x13 (value >>> 8)) .PC (pc + 6))
      .nextPC (pc + 10)) .x13 ((value >>> 8) ||| 64#64)) .PC (pc + 10)).regs.get? .x11 = _
  simp only [read_put_other _ .PC .x11 _ (by decide),
    read_put_other _ .x13 .x11 _ (by decide), read_put_other _ .x12 .x11 _ (by decide),
    read_put_other _ .nextPC .x11 _ (by decide), known]

theorem third_step {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 target
      firstHigh lastHigh status mode) :
    (retireSteps 3).run s = .ok true (afterOri s pc (mappedBytes mapping input 8)) := by
  let value := mappedBytes mapping input 8
  let stage := afterShift8 s pc value
  have frame := protected_after_shift8 footprint s pc value
  have atPC : stage.regs.get? .PC = some (pc + 6) := read_put _ .PC _
  have fetched := fetch_from_initial_frame h.platform frame (pc + 6) 0xe693 0x0406
    (h.codeScope (pc + 6) (by simp)).1
    (h.codeScope (pc + 6) (by simp)).2.1
    (h.codeScope (pc + 6) (by simp)).2.2 h.fetch6 h.misa atPC h.aligned6
  have landing := landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege
  have step := retire_ori stage (pc + 6) (value >>> 8) atPC (shift_value s pc value)
    (by simpa [isRVC, stage] using fetched) landing
  have result := retireSteps_append_one 2 s stage _ (first_steps h).2 step
  simpa [stage, afterOri, value, BitVec.add_assoc] using result

theorem fourth_step {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 target
      firstHigh lastHigh status mode) :
    (retireSteps 4).run s = .ok true (afterStore0 s pc (mappedBytes mapping input 8) physical0) := by
  let value := mappedBytes mapping input 8
  let stage := afterOri s pc value
  let staged := put stage .nextPC (pc + 14)
  have frame := protected_after_ori footprint s pc value
  have atPC : stage.regs.get? .PC = some (pc + 10) := read_put _ .PC _
  have fetched := fetch_from_initial_frame h.platform frame (pc + 10) 0x8023 0x00d5
    (h.codeScope (pc + 10) (by simp)).1
    (h.codeScope (pc + 10) (by simp)).2.1
    (h.codeScope (pc + 10) (by simp)).2.2 h.fetch10 h.misa atPC h.aligned10
  have landing := landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege
  have ptr : staged.regs.get? .x11 = some output :=
    (read_put_other stage .nextPC .x11 _ (by decide)).trans (destination_after_ori s pc value output h.outputReg)
  have src : staged.regs.get? .x13 = some ((value >>> 8) ||| 64#64) :=
    (read_put_other stage .nextPC .x13 _ (by decide)).trans (ori_value s pc value)
  have ptrRead : (rX_bits (r 11)).run staged = .ok output staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 output ptr]
  have srcRead : (rX_bits (r 13)).run staged = .ok ((value >>> 8) ||| 64#64) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 _ src]
  have grant := write_grant_at_stage s stage h.platform _ physical0 (pc + 14) frame h.write0
  have step := retire_store0 stage (pc + 10) output physical0 ((value >>> 8) ||| 64#64) atPC
    (by simpa [isRVC, stage] using fetched) landing
    (by simpa [staged, BitVec.add_assoc] using ptrRead)
    (by simpa [staged, BitVec.add_assoc] using srcRead)
    (by simpa [staged, BitVec.add_assoc] using grant)
  have result := retireSteps_append_one 3 s stage _ (third_step h) step
  simpa [stage, afterStore0, value, BitVec.add_assoc] using result

theorem register_after_ori (s : Machine) (pc value : BitVec 64) (reg : Register)
    (dpc : reg ≠ .PC) (dnext : reg ≠ .nextPC) (d13 : reg ≠ .x13) :
    (afterOri s pc value).regs.get? reg = (afterLoad s pc value).regs.get? reg := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
    (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put
      (afterLoad s pc value) .nextPC (pc + 6)) .x13 (value >>> 8)) .PC (pc + 6))
      .nextPC (pc + 10)) .x13 ((value >>> 8) ||| 64#64)) .PC (pc + 10)).regs.get? reg = _
  simp only [read_put_other _ .PC reg _ dpc, read_put_other _ .x13 reg _ d13,
    read_put_other _ .nextPC reg _ dnext]

theorem loaded_value (s : Machine) (pc value : BitVec 64) :
    (afterLoad s pc value).regs.get? .x12 = some value := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.put s
    .nextPC (pc + 2)) .x12 value) .PC (pc + 2)).regs.get? .x12 = _
  rw [read_put_other _ .PC .x12 _ (by decide)]
  exact read_put _ .x12 _

theorem register_after_store0 (s : Machine) (pc value physical : BitVec 64) (reg : Register)
    (dpc : reg ≠ .PC) (dnext : reg ≠ .nextPC) :
    (afterStore0 s pc value physical).regs.get? reg = (afterOri s pc value).regs.get? reg := by
  change (Quic.RISCV64.LinuxRAM.put (Quic.RISCV64.LinuxRAM.patchRAM
    (Quic.RISCV64.LinuxRAM.put (afterOri s pc value) .nextPC (pc + 14)) physical
    (((value >>> 8).truncate 8) ||| 64#8)) .PC (pc + 14)).regs.get? reg = _
  rw [read_put_other _ .PC reg _ dpc]
  exact read_put_other _ .nextPC reg _ dnext

theorem fifth_step {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 target
      firstHigh lastHigh status mode) :
    (retireSteps 5).run s = .ok true (afterStore1 s pc (mappedBytes mapping input 8) physical0 physical1) := by
  let value := mappedBytes mapping input 8
  let stage := afterStore0 s pc value physical0
  let staged := put stage .nextPC (pc + 18)
  have frame := protected_after_store0 footprint s pc value physical0 h.sep0
  have atPC : stage.regs.get? .PC = some (pc + 14) := read_put _ .PC _
  have fetched := fetch_from_initial_frame h.platform frame (pc + 14) 0x80a3 0x00c5
    (h.codeScope (pc + 14) (by simp)).1
    (h.codeScope (pc + 14) (by simp)).2.1
    (h.codeScope (pc + 14) (by simp)).2.2 h.fetch14 h.misa atPC h.aligned14
  have landing := landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege
  have stagePtr : stage.regs.get? .x11 = some output :=
    (register_after_store0 s pc value physical0 .x11 (by decide) (by decide)).trans
      (destination_after_ori s pc value output h.outputReg)
  have stageSrc : stage.regs.get? .x12 = some value :=
    (register_after_store0 s pc value physical0 .x12 (by decide) (by decide)).trans
      ((register_after_ori s pc value .x12 (by decide) (by decide) (by decide)).trans (loaded_value s pc value))
  have ptr : staged.regs.get? .x11 = some output := (read_put_other stage .nextPC .x11 _ (by decide)).trans stagePtr
  have src : staged.regs.get? .x12 = some value := (read_put_other stage .nextPC .x12 _ (by decide)).trans stageSrc
  have ptrRead : (rX_bits (r 11)).run staged = .ok output staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 output ptr]
  have srcRead : (rX_bits (r 12)).run staged = .ok value staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x12 _ src]
  have grant := write_grant_at_stage s stage h.platform _ physical1 (pc + 18) frame h.write1
  have step := retire_store1 stage (pc + 14) output physical1 value atPC
    (by simpa [isRVC, stage] using fetched) landing
    (by simpa [staged, BitVec.add_assoc] using ptrRead)
    (by simpa [staged, BitVec.add_assoc] using srcRead)
    (by simpa [staged, BitVec.add_assoc] using grant)
  have result := retireSteps_append_one 4 s stage _ (fourth_step h) step
  simpa [stage, afterStore1, value, BitVec.add_assoc] using result

theorem sixth_step {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 target
      firstHigh lastHigh status mode) :
    (retireSteps 6).run s = .ok true (afterZero s pc (mappedBytes mapping input 8) physical0 physical1) := by
  let value := mappedBytes mapping input 8
  let stage := afterStore1 s pc value physical0 physical1
  have frame := protected_after_store1 footprint s pc value physical0 physical1 h.sep0 h.sep1
  have atPC : stage.regs.get? .PC = some (pc + 18) := read_put _ .PC _
  have fetched := fetch_from_initial_frame h.platform frame (pc + 18) 0x4501 0x8082
    (h.codeScope (pc + 18) (by simp)).1
    (h.codeScope (pc + 18) (by simp)).2.1
    (h.codeScope (pc + 18) (by simp)).2.2 h.fetch18 h.misa atPC h.aligned18
  have step := retire_zero stage (pc + 18) atPC (by simpa [isRVC, stage] using fetched)
    (zca_of_frame frame h.misa)
  have result := retireSteps_append_one 5 s stage _ (fifth_step h) step
  simpa [stage, afterZero, value, BitVec.add_assoc] using result

theorem seventh_step {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 target
      firstHigh lastHigh status mode) :
    (retireSteps 7).run s = .ok true (afterReturn s pc (mappedBytes mapping input 8) physical0 physical1 target) := by
  let value := mappedBytes mapping input 8
  let stage := afterZero s pc value physical0 physical1
  have frame := protected_after_zero footprint s pc value physical0 physical1 h.sep0 h.sep1
  have atPC : stage.regs.get? .PC = some (pc + 20) := read_put _ .PC _
  have fetched := fetch_from_initial_frame h.platform frame (pc + 20) 0x8082 lastHigh
    (h.codeScope (pc + 20) (by simp)).1
    (h.codeScope (pc + 20) (by simp)).2.1
    (h.codeScope (pc + 20) (by simp)).2.2 h.fetch20 h.misa atPC h.aligned20
  have link : stage.regs.get? .x1 = some target := by
    rw [← frame.1 .x1 (by simp [ScratchRegister])]
    exact h.link
  have stagedFrame := frame_trans frame (frame_put footprint stage .nextPC (pc + 22) (by simp [ScratchRegister]))
  have step := retire_return stage (pc + 20) target atPC link
    (by simpa [isRVC, stage] using fetched) (zca_of_frame frame h.misa) h.targetAligned
    (by simpa [BitVec.add_assoc] using zca_of_frame stagedFrame h.misa)
    (by simpa [BitVec.add_assoc] using landing_disabled_of_frame stagedFrame h.misa h.supervisor h.machine h.privilege)
  have result := retireSteps_append_one 6 s stage _ (sixth_step h) step
  simpa [stage, afterReturn, value, BitVec.add_assoc] using result

end Quic.Vput2.RISCV64
