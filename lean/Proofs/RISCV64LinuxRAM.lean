-- Adapted from asm-discv5 9ae6457308711f096d360a57705fbfb555f45f87.
-- Ordinary-RAM translation and permissions are explicit caller premises.
import Models.RISCV64LinuxRAM
import LeanRV64D.InstsEnd
import Init.Data.BitVec.Bitblast

noncomputable section

namespace Quic.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RAMMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_read (m : RAMMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM RAMMachine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

/-- The recorded RV64GC profile enables compressed instructions. -/
theorem zca_enabled (s : RAMMachine) (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have cEnabled : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [Quic.RVPlatform.currentlyEnabled.eq_def]
    have cBit : _get_Misa_C 0x800000000014112d#64 = 1#1 := rfl
    simp [run_map, run_read s .misa _ misa, cBit, hartSupports,
      LeanRV64D.Functions.xlen, LeanRV64D.Functions.not]
  rw [Quic.RVPlatform.currentlyEnabled.eq_def]
  simp [run_map, cEnabled, hartSupports]

/-- A zero environment configuration disables user landing-pad enforcement. -/
theorem user_landing_disabled (s : RAMMachine)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (supervisor : s.regs.get? .senvcfg = some 0#64)
    (machine : s.regs.get? .menvcfg = some 0#64) :
    (get_xLPE .User).run s = .ok false s := by
  have sBit : _get_Misa_S 0x800000000014112d#64 = 1#1 := rfl
  simp [get_xLPE, currentlyEnabled, hartSupports, read_senvcfg, run_map, sBit,
    run_read s .misa _ misa, run_read s .senvcfg _ supervisor, run_read s .menvcfg _ machine]
  decide +kernel

/-- The Linux user-mode profile disables landing-pad checks. -/
theorem landing_pads_disabled (s : RAMMachine)
    (privilege : s.regs.get? .cur_privilege = some .User)
    (userLanding : (get_xLPE .User).run s = .ok false s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have csr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [Quic.RVPlatform.currentlyEnabled.eq_def]
    simp [hartSupports]
  rw [Quic.RVPlatform.currentlyEnabled.eq_def]
  simp [run_map, csr, userLanding, run_read s .cur_privilege .User privilege, hartSupports]

theorem read_put (m : RAMMachine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := by
  simp [put]

theorem read_put_other (m : RAMMachine) (r q : Register) (v : RegisterType r) (neq : q ≠ r) :
    (put m r v).regs.get? q = m.regs.get? q := by
  unfold put
  rw [Std.ExtDHashMap.get?_insert]
  simp [Ne.symm neq]

theorem zca_after_nextPC (s : RAMMachine) (next : Address)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_Zca).run (put s .nextPC next) = .ok true (put s .nextPC next) := by
  apply zca_enabled
  exact (read_put_other s .nextPC .misa next (by decide)).trans misa

theorem landing_pads_after_nextPC (s : RAMMachine) (next : Address)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (supervisor : s.regs.get? .senvcfg = some 0#64)
    (machine : s.regs.get? .menvcfg = some 0#64)
    (privilege : s.regs.get? .cur_privilege = some .User) :
    (currentlyEnabled .Ext_Zicfilp).run (put s .nextPC next) = .ok false (put s .nextPC next) := by
  let t := put s .nextPC next
  have mi : t.regs.get? .misa = some 0x800000000014112d#64 :=
    (read_put_other s .nextPC .misa next (by decide)).trans misa
  have su : t.regs.get? .senvcfg = some 0#64 :=
    (read_put_other s .nextPC .senvcfg next (by decide)).trans supervisor
  have ma : t.regs.get? .menvcfg = some 0#64 :=
    (read_put_other s .nextPC .menvcfg next (by decide)).trans machine
  have pr : t.regs.get? .cur_privilege = some .User :=
    (read_put_other s .nextPC .cur_privilege next (by decide)).trans privilege
  exact landing_pads_disabled t pr (user_landing_disabled t mi su ma)

theorem run_next_pc (s : RAMMachine) (pc : Address) :
    (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl

theorem run_tick (s : RAMMachine) (pc : Address) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

theorem permit_jump (s : RAMMachine) (target : Address)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, run_next_pc, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

/-- Construct successful pinned Sail instruction fetch bytes from the OS/physical-RAM grant. -/
theorem fetch_bytes_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {a : Address}
    {width : Nat} (start : Address) (ram : OrdinaryRead mapping s a width (.InstructionFetch ())) :
    (fetch_bytes start a width).run s = .ok (.FetchBytes_Success (mappedBytes mapping a width)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

/-- Stitch the aligned word or halfword fetch granules using the pinned Sail fetch operation.
The caller supplies the granted granules from the stable executable virtual mapping. -/
theorem fetch_from_granules (s : RAMMachine) (pc : Address) (half : BitVec 16) (high : BitVec 16)
    (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
      (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (high ++ half)) s)
    (low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
      (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success half) s)
    (upper : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC half = false →
      (fetch_bytes pc (pc + 2#64) 2).run s = .ok (.FetchBytes_Success high) s) :
    (fetch ()).run s = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) s := by
  have readPC := run_read s .PC pc atPC
  have ziccif : (currentlyEnabled .Ext_Ziccif).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  have upperAddress : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have first : Sail.BitVec.extractLsb (high ++ half) 15 0 = half :=
    BitVec.extractLsb'_append_eq_right
  cases h : is_aligned_vaddr (.Virtaddr pc) 4
  · specialize low h
    cases short : isRVC half
    · specialize upper h short
      simp only [EStateM.run] at readPC compressed ziccif low upper
      simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, aligned,
        compressed, ziccif, h, low, upperAddress, upper, short, Functions.not]
    · simp only [EStateM.run] at readPC compressed ziccif low
      simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, aligned,
        compressed, ziccif, h, low, short, Functions.not]
  · specialize word h
    simp only [EStateM.run] at readPC compressed ziccif word
    cases short : isRVC half <;>
      simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, aligned,
        compressed, ziccif, h, word, first, short, Functions.not]

theorem run_jump_back_16 (s : RAMMachine) (pc next : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc - 16#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 2097136 (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc - 16#64)) := by
  have sign : (sign_extend (m := 64) (2097136 : BitVec 21)) = 18446744073709551600#64 := by
    decide +kernel
  have offset : pc + 18446744073709551600#64 = pc - 16#64 := by
    rw [BitVec.sub_eq_add_neg]
    apply congrArg (pc + ·)
    decide +kernel
  have zeroWrite (m : RAMMachine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign, offset,
    permit_jump s _ aligned compressed, zeroWrite]

theorem run_link_return (s : RAMMachine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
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

theorem halfword_aligned_of_toNat (address : Address) (even : address.toNat % 2 = 0) :
    Sail.BitVec.access address 0 = 0#1 := by
  change BitVec.ofBool (address.getLsbD 0) = 0#1
  have bit : address.getLsbD 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
  rw [bit]
  rfl

theorem word_aligned_of_toNat (address : Address) :
    is_aligned_vaddr (.Virtaddr address) 4 = decide (address.toNat % 4 = 0) := by
  change (Int.tmod (Int.ofNat address.toNat) 4 == 0) = _
  have remainder : (Int.ofNat address.toNat).tmod 4 = Int.ofNat (address.toNat % 4) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 4)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder]
  apply Bool.eq_iff_iff.mpr
  exact (beq_iff_eq.trans Int.ofNat_eq_zero).trans (Iff.of_eq decide_eq_true_eq.symm)

theorem mappedBytes_two (mapping : LinuxMapping) (a : Address) :
    mappedBytes mapping a 2 = mapping.byteAt (a + 1#64) ++ mapping.byteAt a := rfl

theorem mappedBytes_four (mapping : LinuxMapping) (a : Address) :
    mappedBytes mapping a 4 = mappedBytes mapping (a + 2#64) 2 ++ mappedBytes mapping a 2 := by
  simp only [mappedBytes, BitVec.add_assoc]
  change ((mapping.byteAt (a + 3#64) ++ mapping.byteAt (a + 2#64)) ++
    mapping.byteAt (a + 1#64)) ++ mapping.byteAt a =
    (mapping.byteAt (a + 3#64) ++ mapping.byteAt (a + 2#64)) ++
      (mapping.byteAt (a + 1#64) ++ mapping.byteAt a)
  exact BitVec.append_assoc'.symm

theorem virtualByteWrite {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryByteWrite s address physical) (byte : BitVec 8) :
    (vmem_write_addr (.Virtaddr address) 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align : is_aligned_vaddr (.Virtaddr address) 1 = true := by
    simp [is_aligned_vaddr]
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data byte
  have low : Sail.BitVec.extractLsb byte 7 0 = byte := by
    change byte.extractLsb' 0 8 = byte
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem read_word_aligned (address : Address) (aligned : address.toNat % 8 = 0) :
    is_aligned_vaddr (.Virtaddr address) 8 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 8 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 8 = Int.ofNat (address.toNat % 8) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 8)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_word_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 8 = 0) :
    (split_on_page_boundary address 8).run s = .ok (8, 0) s := by
  have low : address &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^3 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(8 : Nat) : Int)) 1 = address + 7#64 := by
    change address + 8#64 - 1#64 = address + 7#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 7#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 7#64) &&& 0xfffffffffffff000#64) = true := by
    rw [← same]
    simp
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    have result : (address &&& 0xfffffffffffff000#64 ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(8 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
      rw [index]
      exact adjacent
    conv =>
      lhs
      arg 1
      arg 2
      cbv
    conv =>
      lhs
      arg 2
      arg 2
      cbv
    exact result

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem word_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data))
    (aligned : address.toNat % 8 = 0) :
    (vmem_read_addr (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 8)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_word_single_page s address aligned
  have align := read_word_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

/-- Lift an ordinary mapped read through the instruction's register address calculation. -/
theorem registerWordRead {mapping : LinuxMapping} {s : RAMMachine}
    {pointer off : Address} (reg : regidx)
    (source : (rX_bits reg).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s (pointer + off) 8 (.Load .Data))
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (pointer + off) 8)) s := by
  have addr : (get_transformed_data_addr reg off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, source, unmasked]
  have value := word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

theorem read_width4_aligned (address : Address) (aligned : address.toNat % 4 = 0) :
    is_aligned_vaddr (.Virtaddr address) 4 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 4 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 4 = Int.ofNat (address.toNat % 4) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 4)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_width4_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 4 = 0) :
    (split_on_page_boundary address 4).run s = .ok (4, 0) s := by
  have low : address &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^2 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(4 : Nat) : Int)) 1 = address + 3#64 := by
    change address + 4#64 - 1#64 = address + 3#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 3#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 3#64) &&& 0xfffffffffffff000#64) = true := by
    rw [← same]
    simp
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    have result : (address &&& 0xfffffffffffff000#64 ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(4 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
      rw [index]
      exact adjacent
    conv =>
      lhs
      arg 1
      arg 2
      cbv
    conv =>
      lhs
      arg 2
      arg 2
      cbv
    exact result

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem width4_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data))
    (aligned : address.toNat % 4 = 0) :
    (vmem_read_addr (.Virtaddr address) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 4)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_width4_single_page s address aligned
  have align := read_width4_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

/-- Lift an ordinary mapped read through the instruction's register address calculation. -/
theorem registerWidth4Read {mapping : LinuxMapping} {s : RAMMachine}
    {pointer off : Address} (reg : regidx)
    (source : (rX_bits reg).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s (pointer + off) 4 (.Load .Data))
    (aligned : (pointer + off).toNat % 4 = 0) :
    (vmem_read reg off 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (pointer + off) 4)) s := by
  have addr : (get_transformed_data_addr reg off (.Load .Data) 4).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, source, unmasked]
  have value := width4_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

theorem read_width1_aligned (address : Address) (aligned : address.toNat % 1 = 0) :
    is_aligned_vaddr (.Virtaddr address) 1 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 1 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 1 = Int.ofNat (address.toNat % 1) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 1)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_width1_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 1 = 0) :
    (split_on_page_boundary address 1).run s = .ok (1, 0) s := by
  have low : address &&& 0#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^0 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(1 : Nat) : Int)) 1 = address + 0#64 := by
    change address + 1#64 - 1#64 = address + 0#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 0#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 0#64) &&& 0xfffffffffffff000#64) = true := by
    rw [← same]
    simp
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    have result : (address &&& 0xfffffffffffff000#64 ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(1 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
      rw [index]
      exact adjacent
    conv =>
      lhs
      arg 1
      arg 2
      cbv
    conv =>
      lhs
      arg 2
      arg 2
      cbv
    exact result

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem width1_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 1 (.Load .Data))
    (aligned : address.toNat % 1 = 0) :
    (vmem_read_addr (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 1)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 1)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_width1_single_page s address aligned
  have align := read_width1_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .User user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

/-- Lift an ordinary mapped read through the instruction's register address calculation. -/
theorem registerWidth1Read {mapping : LinuxMapping} {s : RAMMachine}
    {pointer off : Address} (reg : regidx)
    (source : (rX_bits reg).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s (pointer + off) 1 (.Load .Data))
    (aligned : (pointer + off).toNat % 1 = 0) :
    (vmem_read reg off 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (pointer + off) 1)) s := by
  have addr : (get_transformed_data_addr reg off (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, source, unmasked]
  have value := width1_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

/-- Lift an ordinary byte store through register and offset address calculation. -/
theorem registerByteWrite {s : RAMMachine} {pointer off physical : Address}
    (reg : regidx) (source : (rX_bits reg).run s = .ok pointer s)
    (ram : OrdinaryByteWrite s (pointer + off) physical) (byte : BitVec 8) :
    (vmem_write reg off 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte) := by
  have unmasked := ram.unmasked
  have writes := virtualByteWrite ram byte
  simp only [EStateM.run] at source unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, source, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem patchRAM_at (s : RAMMachine) (physical : Address) (byte : BitVec 8) :
    (patchRAM s physical byte).mem[physical.toNat]? = some byte := by
  simp [patchRAM]

theorem patchRAM_outside (s : RAMMachine) (physical : Address) (byte : BitVec 8)
    (index : Nat) (apart : index ≠ physical.toNat) :
    (patchRAM s physical byte).mem[index]? = s.mem[index]? := by
  unfold patchRAM
  simp [Std.ExtHashMap.getElem?_insert, Ne.symm apart]

/-- A register update leaves physical RAM unchanged. -/
theorem register_update_preserves_ram (s : RAMMachine) (reg : Register) (value : RegisterType reg) :
    (put s reg value).mem = s.mem := rfl

/-- Physical bytes outside both stores are unchanged; physical disjointness
    must be established by the loader, not inferred from virtual addresses. -/
theorem two_output_stores_frame (s : RAMMachine) (a b : Address)
    (x y : BitVec 8) (index : Nat) (ha : index ≠ a.toNat) (hb : index ≠ b.toNat) :
    (patchRAM (patchRAM s a x) b y).mem[index]? = s.mem[index]? := by
  rw [patchRAM_outside _ _ _ _ hb]
  exact patchRAM_outside _ _ _ _ ha

theorem two_output_stores_first (s : RAMMachine) (a b : Address)
    (x y : BitVec 8) (different : a.toNat ≠ b.toNat) :
    (patchRAM (patchRAM s a x) b y).mem[a.toNat]? = some x := by
  rw [patchRAM_outside _ _ _ _ different]
  exact patchRAM_at _ _ _

theorem two_output_stores_preserve_code (s : RAMMachine) (a b : Address)
    (x y : BitVec 8) (code : Nat → Prop)
    (disjointA : ∀ index, code index → index ≠ a.toNat)
    (disjointB : ∀ index, code index → index ≠ b.toNat) :
    ∀ index, code index → (patchRAM (patchRAM s a x) b y).mem[index]? = s.mem[index]? := by
  intro index inCode
  exact two_output_stores_frame s a b x y index (disjointA index inCode) (disjointB index inCode)

/-- Three stores likewise preserve every other physical byte. -/
theorem three_output_stores_frame (s : RAMMachine) (a b c : Address)
    (x y z : BitVec 8) (index : Nat) (ha : index ≠ a.toNat)
    (hb : index ≠ b.toNat) (hc : index ≠ c.toNat) :
    (patchRAM (patchRAM (patchRAM s a x) b y) c z).mem[index]? = s.mem[index]? := by
  rw [patchRAM_outside _ _ _ _ hc]
  exact two_output_stores_frame s a b x y index ha hb

/-- Executable mapping grants for the actual Sail fetch granules. An aligned
    compressed fetch can require two bytes beyond the instruction itself. -/
structure FetchGranules (mapping : LinuxMapping) (s : RAMMachine) (pc : Address)
    (half high : BitVec 16) : Prop where
  word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
    OrdinaryRead mapping s pc 4 (.InstructionFetch ()) ∧ mappedBytes mapping pc 4 = high ++ half
  low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
    OrdinaryRead mapping s pc 2 (.InstructionFetch ()) ∧ mappedBytes mapping pc 2 = half
  upper : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC half = false →
    OrdinaryRead mapping s (pc + 2#64) 2 (.InstructionFetch ()) ∧
      mappedBytes mapping (pc + 2#64) 2 = high

theorem fetch_from_mapping {mapping : LinuxMapping} {s : RAMMachine}
    (pc : Address) (half high : BitVec 16) (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : FetchGranules mapping s pc half high) :
    (fetch ()).run s = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) s := by
  apply fetch_from_granules s pc half high atPC aligned compressed
  · intro alignment
    obtain ⟨ram, image⟩ := grant.word alignment
    simpa only [image] using fetch_bytes_from_RAM pc ram
  · intro alignment
    obtain ⟨ram, image⟩ := grant.low alignment
    simpa only [image] using fetch_bytes_from_RAM pc ram
  · intro alignment full
    obtain ⟨ram, image⟩ := grant.upper alignment full
    simpa only [image] using fetch_bytes_from_RAM pc ram

theorem retire_decoded {s after : RAMMachine} (exec : instruction → SailM ExecutionResult)
    (width : Nat) (instr : instruction) (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (effect : (exec instr).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded exec width instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, effect,
    run_tick after next atNext, run_pure]

theorem retire_base {s after : RAMMachine} (exec : instruction → SailM ExecutionResult)
    (word : BitVec 32) (instr : instruction) (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base word) s)
    (decoded : (encdec_backwards word).run s = .ok instr s)
    (effect : (exec instr).run (put s .nextPC (pc + 4#64)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched exec).run s = .ok true (put after .PC next) := by
  simp only [retireFetched, run_bind, fetched, decoded]
  exact retire_decoded exec 4 instr pc next atPC effect atNext

theorem retire_compressed {s after : RAMMachine} (exec : instruction → SailM ExecutionResult)
    (word : BitVec 16) (instr : instruction) (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC word) s)
    (decoded : (encdec_compressed_backwards word).run s = .ok instr s)
    (effect : (exec instr).run (put s .nextPC (pc + 2#64)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched exec).run s = .ok true (put after .PC next) := by
  simp only [retireFetched, run_bind, fetched, decoded]
  exact retire_decoded exec 2 instr pc next atPC effect atNext

end Quic.RISCV64.LinuxRAM
