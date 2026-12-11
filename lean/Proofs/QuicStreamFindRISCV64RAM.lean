import Models.QuicStreamFindRISCV64RAM
import Proofs.QuicStreamFindRISCV64Steps
import Proofs.RISCV64WordRAM

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

theorem frame_refl (footprint : Nat → Prop) (s : RAMMachine) : Frame footprint s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem frame_trans {footprint : Nat → Prop} {s t u : RAMMachine}
    (st : Frame footprint s t) (tu : Frame footprint t u) : Frame footprint s u :=
  ⟨fun r h => (st.1 r h).trans (tu.1 r h), fun i h => (st.2 i h).trans (tu.2 i h)⟩

theorem frame_put (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (scratch : Scratch reg) : Frame footprint s (put s reg value) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro r unchanged
  exact (read_put_other s reg r value (fun equal => unchanged (equal.symm ▸ scratch))).symm

theorem frame_store (footprint : Nat → Prop) (s : RAMMachine) (physical value : Address)
    (separate : ∀ i, i < 8 → ¬ footprint (physical + BitVec.ofNat 64 i).toNat) :
    Frame footprint s (Quic.RISCV64.WordRAM.patchWord s physical value) := by
  refine ⟨?_, ?_⟩
  · intro r _
    simp [Quic.RISCV64.WordRAM.patchWord, patchRAM,
      show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  · intro index covered
    exact (Quic.RISCV64.WordRAM.patchWord_outside s physical value index
      (fun i hi equal => separate i hi (equal ▸ covered))).symm

theorem fetch_under_frame
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (platform : StableRAM mapping footprint scope)
    {s t : RAMMachine} (frame : Frame footprint s t)
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (initial : InitialFetchGranules mapping s pc half high)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (atPC : t.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1) :
    (fetch ()).run t = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) t := by
  apply fetch_from_mapping pc half high atPC aligned
    (zca_enabled t ((frame.1 .misa (by simp [Scratch])).symm.trans misa))
  constructor
  · intro align
    obtain ⟨read, bytes⟩ := initial.word align
    exact ⟨platform.read frame wordScope read, bytes⟩
  · intro align
    obtain ⟨read, bytes⟩ := initial.low align
    exact ⟨platform.read frame lowScope read, bytes⟩
  · intro align full
    obtain ⟨read, bytes⟩ := initial.upper align full
    exact ⟨platform.read frame upperScope read, bytes⟩

theorem read_under_frame
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (platform : StableRAM mapping footprint scope)
    {s t : RAMMachine} (frame : Frame footprint s t)
    (reg : regidx) (pointer off data : Address) (status : BitVec 64) (mode : SATPMode)
    (source : (rX_bits reg).run t = .ok pointer t)
    (allowed : scope (pointer + off) 8 (.Load .Data))
    (initial : OrdinaryRead mapping s (pointer + off) 8 (.Load .Data))
    (unmasked : (transform_effective_address (.Virtaddr (pointer + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + off)) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (selected : (translationMode .User).run s = .ok mode s)
    (aligned : (pointer + off).toNat % 8 = 0)
    (contents : mappedBytes mapping (pointer + off) 8 = data) :
    (vmem_read reg off 8 (.Load .Data) false false false).run t = .ok (.Ok data) t := by
  rw [← contents]
  exact registerWordRead reg source (platform.transformLoad frame.1 unmasked) status mode
    ((frame.1 .mstatus (by simp [Scratch])).symm.trans atStatus) mp
    ((frame.1 .cur_privilege (by simp [Scratch])).symm.trans user)
    (platform.userMode frame.1 selected) (platform.read frame allowed initial) aligned

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
theorem store_result_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x13 = some address)
    (source : s.regs.get? .x6 = some data) :
    (execute_STORE 0 (r 6) (r 13) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 13)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 address pointer]
  have rd : (rX_bits (r 6)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 13) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 13#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact write_result s _ data rd access



theorem site_fetch_result (row : Nat × Encoding × instruction) (belongs : row ∈ instructions) :
    (if isRVC (siteHalf row.1) then .F_RVC (siteHalf row.1)
      else .F_Base (siteHalf (row.1 + 2) ++ siteHalf row.1)) = row.2.1.fetchResult := by
  simp only [instructions, List.mem_cons, List.mem_nil_iff, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_linked {s after : RAMMachine} (row : Nat × Encoding × instruction)
    (belongs : row ∈ instructions)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok row.2.1.fetchResult s)
    (compression : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (effect : (executeSite row.2.2).run (put s .nextPC (pc + BitVec.ofNat 64 row.2.1.width)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put after .PC next) := by
  have decoded := linked_words_decode s compression landing misa row belongs
  obtain ⟨offset, encoding, instruction⟩ := row
  cases encoding with
  | full word => exact retire_base executeSite word instruction pc next atPC fetched decoded effect atNext
  | compressed half =>
    exact retire_compressed executeSite half instruction pc next atPC fetched decoded effect atNext

end Quic.StreamFind.RISCV64
