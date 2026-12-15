import Proofs.QuicHeapFreeRISCV64Memory
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Store
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail
open HeapAlloc.RISCV64 (patch)
set_option linter.unusedSimpArgs false

theorem loadWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (rs : regidx) (rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g.d.b (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0)
    (dest : (wX_bits rd (mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 8)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨translate, data, unmasked, _⟩ := c.loaded.loads s st _ 8 scope
  have ram : OrdinaryRead (mapping c.g s) s (pointer+sign_extend (m := 64) imm) 8 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.loaded.translation s st
  have user := (c.loaded.live s st).1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]

theorem virtualWrite (c : Call) (st : stable c.g s)
    (address : Address) (scope : canWrite c.g.d.b address 8)
    (aligned : address.toNat % 8 = 0) (value : BitVec 64) :
    (vmem_write_addr (.Virtaddr address) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (c.g.physical address) 8 value) := by
  have ram := c.loaded.stores s st address 8 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := c.loaded.translation s st
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (c.loaded.live s st).1
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data value
  have low : Sail.BitVec.extractLsb value 63 0 = value := by
    change value.extractLsb' 0 64 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]
  rfl


theorem storeWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : canWrite c.g.d.b (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src base 8).run s =
      .ok (.Retire_Success ()) (patch s (c.g.physical (pointer+sign_extend (m := 64) imm)) 8
        (value.setWidth (8*8))) := by
  have grant := c.loaded.stores s st _ 8 scope
  have unm := grant.unmasked
  have writes := virtualWrite c st _ scope align value
  have access :
      (vmem_write base (sign_extend imm) 8 (value.setWidth (8*8)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (c.g.physical (pointer+sign_extend (m := 64) imm)) 8 (value.setWidth (8*8))) := by
    simp only [EStateM.run] at ptr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, ptr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8*8) =
      value.setWidth (8*8) := by
    change (value.extractLsb' 0 64).setWidth 64 = value.setWidth 64
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl

end Quic.HistoryReserve.RVBody
