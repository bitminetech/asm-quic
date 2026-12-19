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
    ordinaryRead_after_register s entry.platform .nextPC _ (by simp [ScratchRegister])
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

/-- The first output store is fetched and retired from entry code and RAM
grants, propagated through the two preceding protected effects. -/
theorem entry_store0 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    let value := (mappedBytes mapping input 4).zeroExtend 64
    let s1 := afterLoad32 s pc value
    let s2 := afterShift8 s1 pc value
    (retireFetched executeSite).run s2 = .ok true
      (afterStore0 s2 pc firstPhysical ((value >>> 8).truncate 8)) := by
  dsimp only
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let s1 := afterLoad32 s pc value
  let s2 := afterShift8 s1 pc value
  let staged := Quic.RISCV64.LinuxRAM.put s2 .nextPC ((pc + 6#64) + 4#64)
  have frame1 : ProtectedFrame footprint s s1 := by
    dsimp [s1, afterLoad32]; apply frame_three_registers <;> simp [ScratchRegister]
  have frame2 : ProtectedFrame footprint s1 s2 := by
    dsimp [s2, afterShift8]; apply frame_three_registers <;> simp [ScratchRegister]
  have frame : ProtectedFrame footprint s s2 := frame_trans frame1 frame2
  have stageFrame : ProtectedFrame footprint s staged :=
    frame_trans frame (frame_put footprint s2 .nextPC _ (by simp [ScratchRegister]))
  have atPC : s2.regs.get? .PC = some (pc + 6#64) := by
    simp [s2, afterShift8, Quic.RISCV64.LinuxRAM.put]
  have outputReg : staged.regs.get? .x11 = some output := by
    simp [staged, s2, s1, afterShift8, afterLoad32, Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert, entry.argOutput]
  have dataReg : staged.regs.get? .x12 = some (value >>> 8) := by
    simp [staged, s2, afterShift8, Quic.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert]
  have pointerRead := read_output_pointer staged output outputReg
  have sourceRead := read_work_register staged (value >>> 8) dataReg
  have aligned : Sail.BitVec.access (pc + 6#64) 0 = 0#1 := by
    have bits : (pc + 6#64).getLsbD 0 = pc.getLsbD 0 := by bv_decide
    have same : Sail.BitVec.access (pc + 6#64) 0 = Sail.BitVec.access pc 0 := by
      unfold Sail.BitVec.access; congr 1
    exact same.trans entry.instructionAlignment
  have sc := entry.fetchScope 6 (by simp [offsets])
  have fetchBase := fetch_from_initial_frame entry.platform frame (pc + 6#64) 0x8023 0x00c5
    (by simpa using sc.1) (by simpa using sc.2.1) (by simpa using sc.2.2)
    entry.fetch2 entry.misa atPC aligned
  have fetched : (fetch ()).run s2 = .ok (.F_Base 0x00c58023) s2 := by
    simpa [isRVC] using fetchBase
  have write : OrdinaryByteWrite staged output firstPhysical :=
    entry.platform.transportWrite s staged output firstPhysical stageFrame.1 stageFrame.2 entry.outputWrite0
  have ram : OrdinaryByteWrite staged (output + sign_extend (m := 64) (0 : BitVec 12)) firstPhysical := by
    have zeroOffset : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := by decide +kernel
    rw [zeroOffset, BitVec.add_zero]
    exact write
  have landing := landing_disabled_of_frame frame entry.misa entry.supervisor entry.machine entry.privilege
  have h := retire_store0 s2 (pc + 6#64) output firstPhysical (value >>> 8)
    atPC fetched landing pointerRead sourceRead ram
  simpa [s1, s2, value, staged, afterStore0, put, Quic.RISCV64.LinuxRAM.put,
    BitVec.add_assoc] using h

/-- The second input read remains available after the first physically
separated output store. -/
theorem entry_load8 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    let value := (mappedBytes mapping input 4).zeroExtend 64
    let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
      ((value >>> 8).truncate 8)
    (retireFetched executeSite).run s3 = .ok true
      (afterLoad8 s3 pc ((mappedBytes mapping input 1).zeroExtend 64)) := by
  dsimp only
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
    ((value >>> 8).truncate 8)
  let staged := Quic.RISCV64.LinuxRAM.put s3 .nextPC ((pc + 10#64) + 4#64)
  have frame : ProtectedFrame footprint s s3 := frame_first_three s pc value firstPhysical footprint entry.firstSeparate
  have sf : ProtectedFrame footprint s staged :=
    frame_trans frame (frame_put footprint s3 .nextPC _ (by simp [ScratchRegister]))
  have atPC : s3.regs.get? .PC = some (pc + 10#64) := by
    simp [s3, afterStore0, Quic.RISCV64.LinuxRAM.put]
  have sourceReg : staged.regs.get? .x10 = some input := by
    simp [staged, s3, afterStore0, afterShift8, afterLoad32, Quic.RISCV64.LinuxRAM.put,
      Quic.RISCV64.LinuxRAM.patchRAM, Std.ExtDHashMap.get?_insert, entry.argInput]
  have source : (rX_bits (.Regidx 10)).run staged = .ok input staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Quic.RISCV64.LinuxRAM.run_read staged .x10 input sourceReg]
  have aligned : Sail.BitVec.access (pc + 10#64) 0 = 0#1 := by
    have bits : (pc + 10#64).getLsbD 0 = pc.getLsbD 0 := by bv_decide
    have same : Sail.BitVec.access (pc + 10#64) 0 = Sail.BitVec.access pc 0 := by
      unfold Sail.BitVec.access; congr 1
    exact same.trans entry.instructionAlignment
  have sc := entry.fetchScope 10 (by simp [offsets])
  have fetchBase := fetch_from_initial_frame entry.platform frame (pc + 10#64) 0x4603 0x0005
    (by simpa using sc.1) (by simpa using sc.2.1) (by simpa using sc.2.2)
    entry.fetch3 entry.misa atPC aligned
  have fetched : (fetch ()).run s3 = .ok (.F_Base 0x00054603) s3 := by
    simpa [isRVC] using fetchBase
  obtain ⟨status, statusReg, mp⟩ := entry.outputWrite0.mstatus
  have atStatus : staged.regs.get? .mstatus = some status := by
    rw [← sf.1 .mstatus (by simp [ScratchRegister])]; exact statusReg
  have user : staged.regs.get? .cur_privilege = some .User := by
    rw [← sf.1 .cur_privilege (by simp [ScratchRegister])]; exact entry.privilege
  obtain ⟨mode, originalMode⟩ := entry.outputWrite0.translationMode
  have trans := entry.platform.userMode s staged mode sf.1 originalMode
  have unmasked := entry.platform.transformLoad s staged input sf.1 entry.inputUnmasked
  have ram := entry.platform.transport s staged input 1 (.Load .Data) sf.1 sf.2 entry.inputScope1 entry.inputRead1
  have landing := landing_disabled_of_frame frame entry.misa entry.supervisor entry.machine entry.privilege
  have readAligned : input.toNat % 1 = 0 := Nat.mod_one _
  have h := retire_load8 s3 mapping (pc + 10#64) input status mode atPC fetched landing
    source unmasked atStatus mp user trans ram readAligned
  simpa [s3, value, staged, afterLoad8, put, Quic.RISCV64.LinuxRAM.put,
    BitVec.add_assoc] using h

/-- The second output store follows from the original write grant after
propagating it across the first store and four modeled retirements. -/
theorem entry_store1 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    let value := (mappedBytes mapping input 4).zeroExtend 64
    let low := (mappedBytes mapping input 1).zeroExtend 64
    let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
      ((value >>> 8).truncate 8)
    let s4 := afterLoad8 s3 pc low
    (retireFetched executeSite).run s4 = .ok true
      (afterStore1 s4 pc secondPhysical (low.truncate 8)) := by
  dsimp only
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let low := (mappedBytes mapping input 1).zeroExtend 64
  let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
    ((value >>> 8).truncate 8)
  let s4 := afterLoad8 s3 pc low
  let staged := Quic.RISCV64.LinuxRAM.put s4 .nextPC ((pc + 14#64) + 4#64)
  have frame3 : ProtectedFrame footprint s s3 := frame_first_three s pc value firstPhysical footprint entry.firstSeparate
  have frame4 : ProtectedFrame footprint s3 s4 := by
    dsimp [s4, afterLoad8]; apply frame_three_registers <;> simp [ScratchRegister]
  have frame : ProtectedFrame footprint s s4 := frame_trans frame3 frame4
  have sf : ProtectedFrame footprint s staged :=
    frame_trans frame (frame_put footprint s4 .nextPC _ (by simp [ScratchRegister]))
  have atPC : s4.regs.get? .PC = some (pc + 14#64) := by
    simp [s4, afterLoad8, Quic.RISCV64.LinuxRAM.put]
  have outputReg : staged.regs.get? .x11 = some output := by
    simp [staged, s4, s3, afterLoad8, afterStore0, afterShift8, afterLoad32,
      Quic.RISCV64.LinuxRAM.put, Quic.RISCV64.LinuxRAM.patchRAM,
      Std.ExtDHashMap.get?_insert, entry.argOutput]
  have dataReg : staged.regs.get? .x12 = some low := by
    simp [staged, s4, afterLoad8, Quic.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert]
  have pointerRead := read_output_pointer staged output outputReg
  have sourceRead := read_work_register staged low dataReg
  have aligned : Sail.BitVec.access (pc + 14#64) 0 = 0#1 := by
    have bits : (pc + 14#64).getLsbD 0 = pc.getLsbD 0 := by bv_decide
    have same : Sail.BitVec.access (pc + 14#64) 0 = Sail.BitVec.access pc 0 := by
      unfold Sail.BitVec.access; congr 1
    exact same.trans entry.instructionAlignment
  have sc := entry.fetchScope 14 (by simp [offsets])
  have fetchBase := fetch_from_initial_frame entry.platform frame (pc + 14#64) 0x80a3 0x00c5
    (by simpa using sc.1) (by simpa using sc.2.1) (by simpa using sc.2.2)
    entry.fetch4 entry.misa atPC aligned
  have fetched : (fetch ()).run s4 = .ok (.F_Base 0x00c580a3) s4 := by
    simpa [isRVC] using fetchBase
  have write : OrdinaryByteWrite staged (output + 1#64) secondPhysical :=
    entry.platform.transportWrite s staged _ _ sf.1 sf.2 entry.outputWrite1
  have ram : OrdinaryByteWrite staged (output + sign_extend (m := 64) (1 : BitVec 12)) secondPhysical := by
    have oneOffset : sign_extend (m := 64) (1 : BitVec 12) = 1#64 := by decide +kernel
    rw [oneOffset]; exact write
  have landing := landing_disabled_of_frame frame entry.misa entry.supervisor entry.machine entry.privilege
  have h := retire_store1 s4 (pc + 14#64) output secondPhysical low
    atPC fetched landing pointerRead sourceRead ram
  simpa [s3, s4, value, low, staged, afterStore1, put, Quic.RISCV64.LinuxRAM.put,
    BitVec.add_assoc] using h

/-- The first five modeled effects preserve the protected platform footprint. -/
theorem entry_frame5 (s : RAMMachine) (pc value low firstPhysical secondPhysical : Address)
    (footprint : Nat → Prop) (firstSeparate : ¬ footprint firstPhysical.toNat)
    (secondSeparate : ¬ footprint secondPhysical.toNat) :
    let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
      ((value >>> 8).truncate 8)
    let s4 := afterLoad8 s3 pc low
    ProtectedFrame footprint s (afterStore1 s4 pc secondPhysical (low.truncate 8)) := by
  dsimp only
  let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
    ((value >>> 8).truncate 8)
  let s4 := afterLoad8 s3 pc low
  have frame3 : ProtectedFrame footprint s s3 := frame_first_three s pc value firstPhysical footprint firstSeparate
  have frame4 : ProtectedFrame footprint s3 s4 := by
    dsimp [s4, afterLoad8]; apply frame_three_registers <;> simp [ScratchRegister]
  have frame5 : ProtectedFrame footprint s4 (afterStore1 s4 pc secondPhysical (low.truncate 8)) := by
    dsimp [afterStore1]
    apply frame_register_store_register <;> simp [ScratchRegister, secondSeparate]
  exact frame_trans (frame_trans frame3 frame4) frame5

/-- The fixed success status instruction is fetched from the initial code image. -/
theorem entry_zero (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    let value := (mappedBytes mapping input 4).zeroExtend 64
    let low := (mappedBytes mapping input 1).zeroExtend 64
    let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
      ((value >>> 8).truncate 8)
    let s5 := afterStore1 (afterLoad8 s3 pc low) pc secondPhysical (low.truncate 8)
    (retireFetched executeSite).run s5 = .ok true (afterZero s5 pc) := by
  dsimp only
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let low := (mappedBytes mapping input 1).zeroExtend 64
  let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
    ((value >>> 8).truncate 8)
  let s5 := afterStore1 (afterLoad8 s3 pc low) pc secondPhysical (low.truncate 8)
  have frame : ProtectedFrame footprint s s5 :=
    entry_frame5 s pc value low firstPhysical secondPhysical footprint entry.firstSeparate entry.secondSeparate
  have atPC : s5.regs.get? .PC = some (pc + 18#64) := by
    simp [s5, afterStore1, Quic.RISCV64.LinuxRAM.put]
  have aligned : Sail.BitVec.access (pc + 18#64) 0 = 0#1 := by
    have bits : (pc + 18#64).getLsbD 0 = pc.getLsbD 0 := by bv_decide
    have same : Sail.BitVec.access (pc + 18#64) 0 = Sail.BitVec.access pc 0 := by
      unfold Sail.BitVec.access; congr 1
    exact same.trans entry.instructionAlignment
  have sc := entry.fetchScope 18 (by simp [offsets])
  obtain ⟨high, grant⟩ := entry.fetch5
  have fetchBase := fetch_from_initial_frame entry.platform frame (pc + 18#64) 0x4501 high
    (by simpa using sc.1) (by simpa using sc.2.1) (by simpa using sc.2.2)
    grant entry.misa atPC aligned
  have fetched : (fetch ()).run s5 = .ok (.F_RVC 0x4501) s5 := by
    simpa [isRVC] using fetchBase
  have h := retire_zero s5 (pc + 18#64) atPC fetched (zca_of_frame frame entry.misa)
  simpa [s5, s3, value, low, afterZero, put, Quic.RISCV64.LinuxRAM.put,
    BitVec.add_assoc] using h

/-- The return instruction uses the initial link register and the initial
executable grant after both disjoint stores. -/
theorem entry_return (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    let value := (mappedBytes mapping input 4).zeroExtend 64
    let low := (mappedBytes mapping input 1).zeroExtend 64
    let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
      ((value >>> 8).truncate 8)
    let s5 := afterStore1 (afterLoad8 s3 pc low) pc secondPhysical (low.truncate 8)
    let s6 := afterZero s5 pc
    (retireFetched executeSite).run s6 = .ok true (afterReturn s6 pc target) := by
  dsimp only
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let low := (mappedBytes mapping input 1).zeroExtend 64
  let s3 := afterStore0 (afterShift8 (afterLoad32 s pc value) pc value) pc firstPhysical
    ((value >>> 8).truncate 8)
  let s5 := afterStore1 (afterLoad8 s3 pc low) pc secondPhysical (low.truncate 8)
  let s6 := afterZero s5 pc
  let staged := Quic.RISCV64.LinuxRAM.put s6 .nextPC ((pc + 20#64) + 2#64)
  have frame5 : ProtectedFrame footprint s s5 :=
    entry_frame5 s pc value low firstPhysical secondPhysical footprint entry.firstSeparate entry.secondSeparate
  have frame6 : ProtectedFrame footprint s5 s6 := by
    dsimp [s6, afterZero]; apply frame_three_registers <;> simp [ScratchRegister]
  have frame : ProtectedFrame footprint s s6 := frame_trans frame5 frame6
  have sf : ProtectedFrame footprint s staged :=
    frame_trans frame (frame_put footprint s6 .nextPC _ (by simp [ScratchRegister]))
  have atPC : s6.regs.get? .PC = some (pc + 20#64) := by
    simp [s6, afterZero, Quic.RISCV64.LinuxRAM.put]
  have link : s6.regs.get? .x1 = some target := by
    rw [← frame.1 .x1 (by simp [ScratchRegister])]; exact entry.link
  have aligned : Sail.BitVec.access (pc + 20#64) 0 = 0#1 := by
    have bits : (pc + 20#64).getLsbD 0 = pc.getLsbD 0 := by bv_decide
    have same : Sail.BitVec.access (pc + 20#64) 0 = Sail.BitVec.access pc 0 := by
      unfold Sail.BitVec.access; congr 1
    exact same.trans entry.instructionAlignment
  have sc := entry.fetchScope 20 (by simp [offsets])
  obtain ⟨high, grant⟩ := entry.fetch6
  have fetchBase := fetch_from_initial_frame entry.platform frame (pc + 20#64) 0x8082 high
    (by simpa using sc.1) (by simpa using sc.2.1) (by simpa using sc.2.2)
    grant entry.misa atPC aligned
  have fetched : (fetch ()).run s6 = .ok (.F_RVC 0x8082) s6 := by
    simpa [isRVC] using fetchBase
  have h := retire_return s6 (pc + 20#64) target atPC link fetched (zca_of_frame frame entry.misa)
    entry.targetAlignment (zca_of_frame sf entry.misa)
    (landing_disabled_of_frame sf entry.misa entry.supervisor entry.machine entry.privilege)
  simpa [s6, s5, s3, value, low, staged, afterReturn, put, Quic.RISCV64.LinuxRAM.put,
    BitVec.add_assoc] using h

/-- Complete fetched entry-to-return theorem for the scoped RV64GC target.
It depends on the explicit stable platform contract in ScopedEntry; this is
not the complete equal baseline or an actual-artifact binding. -/
theorem scopedCall : ScopedExpected := by
  intro s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  let value := (mappedBytes mapping input 4).zeroExtend 64
  let low := (mappedBytes mapping input 1).zeroExtend 64
  let s1 := afterLoad32 s pc value
  let s2 := afterShift8 s1 pc value
  let s3 := afterStore0 s2 pc firstPhysical ((value >>> 8).truncate 8)
  let s4 := afterLoad8 s3 pc low
  let s5 := afterStore1 s4 pc secondPhysical (low.truncate 8)
  let s6 := afterZero s5 pc
  let s7 := afterReturn s6 pc target
  have h0 : (retireFetched executeSite).run s = .ok true s1 := by
    exact entry_load32 s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have h1 : (retireFetched executeSite).run s1 = .ok true s2 := by
    exact entry_shift8 s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have h2 : (retireFetched executeSite).run s2 = .ok true s3 := by
    exact entry_store0 s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have h3 : (retireFetched executeSite).run s3 = .ok true s4 := by
    exact entry_load8 s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have h4 : (retireFetched executeSite).run s4 = .ok true s5 := by
    exact entry_store1 s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have h5 : (retireFetched executeSite).run s5 = .ok true s6 := by
    exact entry_zero s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have h6 : (retireFetched executeSite).run s6 = .ok true s7 := by
    exact entry_return s pc input output firstPhysical secondPhysical target mapping footprint scope entry
  have whole := retire_seven s s1 s2 s3 s4 s5 s6 s7 h0 h1 h2 h3 h4 h5 h6
  simpa [s7, s6, s5, s4, s3, s2, s1, value, low, expectedState] using whole

#print axioms scopedCall

end Quic.Put16.RISCV64
