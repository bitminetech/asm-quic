import Requirements.QuicPut16RISCV64Scoped
import Proofs.QuicPut16RISCV64

noncomputable section
namespace Quic.Put16.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- The initial fetch comes from the independently stated code grant and the
pinned Sail fetch semantics. -/
theorem entry_fetch0 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    (fetch ()).run s = .ok (.F_Base 0x00056603) s := by
  have h := fetch_from_mapping pc 0x6603 0x0005 entry.atPC entry.instructionAlignment
    (zca_enabled s entry.misa) (initialFetchGranules_to_fetchGranules entry.fetch0)
  simpa [isRVC] using h

/-- The entry-state read and target-platform premises discharge the first
actual Sail load retirement; no intermediate success is assumed. -/
theorem entry_load32 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    (retireFetched executeSite).run s = .ok true
      (afterLoad32 s pc ((mappedBytes mapping input 4).zeroExtend 64)) := by
  let staged := Quic.RISCV64.LinuxRAM.put s .nextPC (pc + 4#64)
  have frame : ControlsAgree s staged := controls_put_scratch s .nextPC _ (by simp [ScratchRegister])
  have sourceReg : staged.regs.get? .x10 = some input := by
    exact (read_put_other s .nextPC .x10 _ (by decide)).trans entry.argInput
  have source : (rX_bits (.Regidx 10)).run staged = .ok input staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Quic.RISCV64.LinuxRAM.run_read staged .x10 input sourceReg]
  have unmasked := entry.platform.transformLoad s staged input frame entry.inputUnmasked
  obtain ⟨status, statusReg, mp⟩ := entry.outputWrite0.mstatus
  have atStatus : staged.regs.get? .mstatus = some status :=
    (read_put_other s .nextPC .mstatus _ (by decide)).trans statusReg
  have user : staged.regs.get? .cur_privilege = some .User :=
    (read_put_other s .nextPC .cur_privilege _ (by decide)).trans entry.privilege
  obtain ⟨mode, originalMode⟩ := entry.outputWrite0.translationMode
  have trans := entry.platform.userMode s staged mode frame originalMode
  have ram : OrdinaryRead mapping staged input 4 (.Load .Data) :=
    ordinaryRead_after_register entry.platform s .nextPC _ (by simp [ScratchRegister])
      input 4 (.Load .Data) entry.inputScope4 entry.inputRead4
  have aligned : input.toNat % 4 = 0 := by
    have h := entry.inputAlignment
    omega
  have landing := landing_pads_disabled s entry.privilege
    (user_landing_disabled s entry.misa entry.supervisor entry.machine)
  have h := retire_load32 s mapping pc input status mode entry.atPC
    (entry_fetch0 s pc input output firstPhysical secondPhysical target mapping footprint scope entry)
    landing source unmasked atStatus mp user trans ram aligned
  simpa [afterLoad32, put, Quic.RISCV64.LinuxRAM.put, staged] using h

/-- Fetch and retire the compressed shift using the original code grant and
an explicitly derived frame for the first load. -/
theorem entry_shift8 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    let value := (mappedBytes mapping input 4).zeroExtend 64
    let s1 := afterLoad32 s pc value
    (retireFetched executeSite).run s1 = .ok true (afterShift8 s1 pc value) := by
  dsimp only
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let s1 := afterLoad32 s pc value
  have frame : ProtectedFrame footprint s s1 := by
    dsimp [s1, afterLoad32]
    apply frame_three_registers <;> simp [ScratchRegister]
  have atPC : s1.regs.get? .PC = some (pc + 4#64) := by
    simp [s1, afterLoad32, Quic.RISCV64.LinuxRAM.put]
  have loaded : s1.regs.get? .x12 = some value := by
    simp [s1, afterLoad32, Quic.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert]
  have aligned : Sail.BitVec.access (pc + 4#64) 0 = 0#1 := by
    have bits : (pc + 4#64).getLsbD 0 = pc.getLsbD 0 := by bv_decide
    have same : Sail.BitVec.access (pc + 4#64) 0 = Sail.BitVec.access pc 0 := by
      unfold Sail.BitVec.access
      congr 1
    exact same.trans entry.instructionAlignment
  have scope4 := entry.fetchScope 4 (by simp [offsets])
  obtain ⟨high, grant⟩ := entry.fetch1
  have fetched := fetch_from_initial_frame entry.platform frame (pc + 4#64) 0x8221 high
    (by simpa using scope4.1) (by simpa using scope4.2.1) (by simpa using scope4.2.2)
    grant entry.misa atPC aligned
  have fetchedShift : (fetch ()).run s1 = .ok (.F_RVC 0x8221) s1 := by
    simpa [isRVC] using fetched
  have h := retire_shift8 s1 (pc + 4#64) value atPC loaded fetchedShift
    (zca_of_frame frame entry.misa)
  simpa [s1, value, afterShift8, put, Quic.RISCV64.LinuxRAM.put, BitVec.add_assoc] using h

end Quic.Put16.RISCV64
