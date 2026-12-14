import Proofs.QuicShellSockaddrRISCV64Effects

noncomputable section

namespace Quic.ShellSockaddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem read_width2_aligned (address : Address) (aligned : address.toNat % 2 = 0) :
    is_aligned_vaddr (.Virtaddr address) 2 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 2 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 2 = Int.ofNat (address.toNat % 2) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 2)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_width2_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 2 = 0) :
    (split_on_page_boundary address 2).run s = .ok (2, 0) s := by
  have low : address &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^1 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(2 : Nat) : Int)) 1 = address + 1#64 := by
    change address + 2#64 - 1#64 = address + 1#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 1#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 1#64) &&& 0xfffffffffffff000#64) = true := by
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
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(2 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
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

theorem virtualWrite2 {s : RAMMachine} {address physical : Address}
    (g : WriteGrant s address physical 2) (aligned : address.toNat % 2 = 0)
    (status : Address) (mode : SATPMode) (atStatus : s.regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1) (user : s.regs.get? .cur_privilege = some .User)
    (translated : (translationMode .User).run s = .ok mode s)
    (value : BitVec 16) :
    (vmem_write_addr (.Virtaddr address) 2 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s physical (n := 2) value) := by
  have ms := run_read s .mstatus status atStatus
  have pl := run_read s .cur_privilege .User user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have align := read_width2_aligned address aligned
  have page := read_width2_single_page s address aligned
  have storeAddress := g.translated
  have permit := g.permitted
  have data := g.written value
  have low : Sail.BitVec.extractLsb value 15 0 = value := by
    change value.extractLsb' 0 16 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv translated storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    translated, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem virtualWrite4 {s : RAMMachine} {address physical : Address}
    (g : WriteGrant s address physical 4) (aligned : address.toNat % 4 = 0)
    (status : Address) (mode : SATPMode) (atStatus : s.regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1) (user : s.regs.get? .cur_privilege = some .User)
    (translated : (translationMode .User).run s = .ok mode s)
    (value : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s physical (n := 4) value) := by
  have ms := run_read s .mstatus status atStatus
  have pl := run_read s .cur_privilege .User user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have align := read_width4_aligned address aligned
  have page := read_width4_single_page s address aligned
  have storeAddress := g.translated
  have permit := g.permitted
  have data := g.written value
  have low : Sail.BitVec.extractLsb value 31 0 = value := by
    change value.extractLsb' 0 32 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv translated storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    translated, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem virtualWrite8 {s : RAMMachine} {address physical : Address}
    (g : WriteGrant s address physical 8) (aligned : address.toNat % 8 = 0)
    (status : Address) (mode : SATPMode) (atStatus : s.regs.get? .mstatus = some status)
    (mp : _get_Mstatus_MPRV status = 0#1) (user : s.regs.get? .cur_privilege = some .User)
    (translated : (translationMode .User).run s = .ok mode s)
    (value : BitVec 64) :
    (vmem_write_addr (.Virtaddr address) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s physical (n := 8) value) := by
  have ms := run_read s .mstatus status atStatus
  have pl := run_read s .cur_privilege .User user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, mp]
  have align := read_word_aligned address aligned
  have page := read_word_single_page s address aligned
  have storeAddress := g.translated
  have permit := g.permitted
  have data := g.written value
  have low : Sail.BitVec.extractLsb value 63 0 = value := by
    change value.extractLsb' 0 64 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv translated storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    translated, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem registerWrite {s : RAMMachine} {reg : regidx} {pointer off physical : Address} {n : Nat}
    (value : BitVec (8 * n))
    (base : (rX_bits reg).run s = .ok pointer s)
    (g : WriteGrant s (pointer + off) physical n)
    (write : (vmem_write_addr (.Virtaddr (pointer + off)) n value
      (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s physical (n := n) value)) :
    (vmem_write reg off n value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s physical (n := n) value) := by
  have unm := g.unmasked
  simp only [EStateM.run] at base unm write
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, base, unm, write,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem executeStore {s t : RAMMachine} {rs ptr : regidx} (imm : BitVec 12)
    (n : Nat) (data : Address) (supported : n = 2 ∨ n = 4 ∨ n = 8) (width : (n ≤b LeanRV64D.Functions.xlen_bytes) = true)
    (reg : (rX_bits rs).run s = .ok data s)
    (write : (vmem_write ptr (imm.signExtend 64) n (data.extractLsb' 0 (8 * n))
      (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm rs ptr n).run s = .ok (.Retire_Success ()) t := by
  have checked : ((PreSail.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := by
    rw [width]
    rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat n) * 8 - 1).toNat 0).setWidth (8 * n)
      = data.extractLsb' 0 (8 * n) := by
    obtain rfl | rfl | rfl := supported <;> rfl
  simp only [execute_STORE, run_bind, checked, reg, run_pure]
  erw [low, write]
  rfl

end Quic.ShellSockaddr.RISCV64
