import Models.QuicNonceRISCV64RAM
import Proofs.RISCV64LinuxRAM
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem virtualWidth4Write {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryWidth4Write s address physical) (aligned : address.toNat % 4 = 0) (word : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch32 s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_width4_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := read_width4_single_page s address aligned
  have data := ram.data word
  have low : Sail.BitVec.extractLsb word 31 0 = word := by
    change word.extractLsb' 0 32 = word
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]


theorem patch32Outside (s : RAMMachine) (physical : Address) (value : BitVec 32) (index : Nat)
    (outside : ∀ i, i < 4 → index ≠ (physical + BitVec.ofNat 64 i).toNat) :
    (patch32 s physical value).mem[index]? = s.mem[index]? := by
  unfold patch32
  change (patchRAM (patchRAM (patchRAM (patchRAM s _ _) _ _) _ _) _ _).mem[index]? = _
  rw [patchRAM_outside _ _ _ _ (outside 3 (by decide)),
    patchRAM_outside _ _ _ _ (outside 2 (by decide)),
    patchRAM_outside _ _ _ _ (outside 1 (by decide)),
    patchRAM_outside _ _ _ _ (outside 0 (by decide))]

theorem patch32Frame (footprint : Nat → Prop) (s : RAMMachine) (physical : Address) (value : BitVec 32)
    (separate : ∀ i, i < 4 → ¬ footprint (physical + BitVec.ofNat 64 i).toNat) :
    ProtectedFrame footprint s (patch32 s physical value) := by
  unfold patch32
  exact frame_trans (frame_patch _ _ _ _ (separate 0 (by decide)))
    (frame_trans (frame_patch _ _ _ _ (separate 1 (by decide)))
      (frame_trans (frame_patch _ _ _ _ (separate 2 (by decide)))
        (frame_patch _ _ _ _ (separate 3 (by decide)))))

theorem registerWidth4Write {s : RAMMachine} {pointer off physical : Address}
    (reg : regidx) (source : (rX_bits reg).run s = .ok pointer s)
    (ram : OrdinaryWidth4Write s (pointer + off) physical)
    (aligned : (pointer + off).toNat % 4 = 0) (word : BitVec 32) :
    (vmem_write reg off 4 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch32 s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWidth4Write ram aligned word
  simp only [EStateM.run] at source unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, source, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

end Quic.Nonce.RISCV64
