import Proofs.QuicLayoutRVCore
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem alignedWord (base : Address) (aligned : base.toNat % 8 = 0)
    (offset : Nat) (offsetAligned : offset % 8 = 0) :
    (base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, offsetAligned]

private theorem wordStore {s : RAMMachine} (src base : Arg)
    (ptr physical word : Address) (imm : BitVec 12)
    (rp : base.read s = some ptr) (rv : src.read s = some word)
    (ram : OrdinaryWordWrite s (ptr + imm.signExtend 64) physical)
    (aligned : (ptr + imm.signExtend 64).toNat % 8 = 0) :
    (execute_STORE imm src.index base.index 8).run s =
      .ok (.Retire_Success ()) (patchWord s physical word) := by
  have rp := readArg s base ptr rp
  have rv := readArg s src word rv
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  have access : (vmem_write base.index (imm.signExtend 64) 8 word (.Store .Data)
      false false false).run s = .ok (.Ok true) (patchWord s physical word) := by
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth
      (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    simp
  simp only [execute_STORE, run_bind, run_pure, width, rv]
  erw [low, access]
  rfl

def storeAt (c : Context) (s : RAMMachine) (off field : Nat) (word : Address) :=
  put (patchWord (staged c s off) (c.physical + BitVec.ofNat 64 field) word)
    .PC (addressAt c off)

theorem storeRegister (c : Context) (s : RAMMachine) (off field : Nat)
    (word : Address) (src : Arg) : src.read (storeAt c s off field word) = src.read s := by
  rw [storeAt, readArg_atPC]
  change src.read (staged c s off) = _
  exact readArg_atNext _ _ _

theorem storeAtSite {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {off : Nat} (start : AtSite entry.context s off)
    (next field : Nat) (fieldIn : field ∈ ([0, 8, 16, 24] : List Nat))
    (room : resultSize ≤ (key entry.context).outputExtent) (word : Address) :
    AtSite entry.context (storeAt entry.context s next field word) next := by
  have separate (i : Nat) (hi : i < 8) :
      ¬ entry.context.footprint
        ((entry.context.physical + BitVec.ofNat 64 field) + BitVec.ofNat 64 i).toNat := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply h.separate
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at fieldIn
    simp only [Nat.lt_min]
    exact ⟨by unfold resultSize; omega, by unfold resultSize at room; omega⟩
  exact ⟨frame_trans (stageFrame start next)
    (frame_trans (frame_patchWord _ _ _ _ separate)
      (frame_put _ _ .PC _ (by simp [ScratchRegister]))), read_put _ _ _⟩

theorem retireStore {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {row : InstructionSite} (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (src base : Arg) (word : Address) (value : src.read s = some word)
    (ptr : base.read s = some entry.context.outputPtr)
    (field : Nat) (fieldIn : field ∈ ([0, 8, 16, 24] : List Nat))
    (room : resultSize ≤ (key entry.context).outputExtent)
    (imm : BitVec 12) (immWord : imm.signExtend 64 = BitVec.ofNat 64 field)
    (exec : expand row.instruction = .STORE (imm, src.index, base.index, 8)) :
    BeforeReturn s [observe s row.encoding.width row.instruction]
      (storeAt entry.context s (row.offset + row.encoding.width) field word) := by
  let c := entry.context
  let next := row.offset + row.encoding.width
  let st := staged c s next
  have inBounds : field + 8 ≤ (key entry.context).outputExtent := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at fieldIn
    unfold resultSize at room
    omega
  have aligned : field % 8 = 0 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at fieldIn
    rcases fieldIn with rfl | rfl | rfl | rfl <;> decide
  have rp : base.read st = some c.outputPtr := (readArg_atNext _ _ _).trans ptr
  have rv : src.read st = some word := (readArg_atNext _ _ _).trans value
  have ram := h.wordPlatform.transport c.entry st _ _ (stageFrame start next)
    (h.outputWord field fieldIn inBounds)
  have run := wordStore src base c.outputPtr (c.physical + BitVec.ofNat 64 field)
    word imm rp rv (by rwa [immWord])
    (by rw [immWord]; exact alignedWord _ h.outputAligned _ aligned)
  have retired := retire_decoded (s := s)
    (after := patchWord st (c.physical + BitVec.ofNat 64 field) word)
    executeSite row.encoding.width row.instruction
    (addressAt c row.offset) (addressAt c next) start.pc
    (by rw [addressAt_add, executeSite, exec]; exact run)
    (show st.regs.get? .nextPC = some (addressAt c next) from read_put _ _ _)
  exact .next (fetchSite h listed start.frame start.pc) ordinary retired (.nil _)

end Quic.Layout.RISCV64
