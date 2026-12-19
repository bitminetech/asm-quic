import Requirements.QuicPut24RISCV64Entry
import Proofs.QuicPut24RISCV64

noncomputable section
namespace Quic.Put24.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.RISCV64 Quic.RISCV64.LinuxRAM

private theorem runInput (s : Machine) (input : Address) (known : s.regs.get? .x10 = some input) :
    (rX_bits (.Regidx 10)).run s = .ok input s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 input known]

theorem first_steps {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 physical2 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 physical2 target
      firstHigh lastHigh status mode) :
    (retireSteps 1).run s = .ok true (afterLoad s pc (mappedBytes mapping input 8)) ∧
    (retireSteps 2).run s = .ok true (afterShift16 s pc (mappedBytes mapping input 8)) := by
  let value := mappedBytes mapping input 8
  let staged := Quic.Put24.RISCV64.put s .nextPC (pc + 2)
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
  have fetch1 := fetch_from_initial_frame h.platform frame1 (pc + 2) 0x5293 0x0106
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


theorem later_prefixes {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 physical2 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 physical2 target
      firstHigh lastHigh status mode) :
    (retireSteps 3).run s = .ok true (afterStore0 s pc (mappedBytes mapping input 8) physical0) ∧
    (retireSteps 4).run s = .ok true (afterShift8 s pc (mappedBytes mapping input 8) physical0) ∧
    (retireSteps 5).run s = .ok true (afterStore1 s pc (mappedBytes mapping input 8) physical0 physical1) ∧
    (retireSteps 6).run s = .ok true (afterStore2 s pc (mappedBytes mapping input 8) physical0 physical1 physical2) ∧
    (retireSteps 7).run s = .ok true (afterZero s pc (mappedBytes mapping input 8) physical0 physical1 physical2) ∧
    (retireSteps 8).run s = .ok true (afterReturn s pc (mappedBytes mapping input 8) physical0 physical1 physical2 target) := by
  let value := mappedBytes mapping input 8
  let s2 := afterShift16 s pc value
  let s3 := afterStore0 s pc value physical0
  let s4 := afterShift8 s pc value physical0
  let s5 := afterStore1 s pc value physical0 physical1
  let s6 := afterStore2 s pc value physical0 physical1 physical2
  have frame2 := protected_after_shift16 footprint s pc value
  have frame3 := protected_after_store0 footprint s pc value physical0 h.sep0
  have frame4 := protected_after_shift8 footprint s pc value physical0 h.sep0
  have frame5 := protected_after_store1 footprint s pc value physical0 physical1 h.sep0 h.sep1
  have frame6 := protected_after_store2 footprint s pc value physical0 physical1 physical2 h.sep0 h.sep1 h.sep2
  have pc2 : s2.regs.get? .PC = some (pc + 6) := read_put _ .PC _
  have pc3 : s3.regs.get? .PC = some (pc + 10) := read_put _ .PC _
  have pc4 : s4.regs.get? .PC = some (pc + 14) := read_put _ .PC _
  have pc5 : s5.regs.get? .PC = some (pc + 18) := read_put _ .PC _
  have pc6 : s6.regs.get? .PC = some (pc + 22) := read_put _ .PC _
  have f6 := fetch_from_initial_frame h.platform frame2 (pc + 6) 0x8023 0x0055
    (h.codeScope (pc + 6) (by simp)).1
    (h.codeScope (pc + 6) (by simp)).2.1
    (h.codeScope (pc + 6) (by simp)).2.2 h.fetch6 h.misa pc2 h.aligned6
  have f10 := fetch_from_initial_frame h.platform frame3 (pc + 10) 0x5293 0x0086
    (h.codeScope (pc + 10) (by simp)).1
    (h.codeScope (pc + 10) (by simp)).2.1
    (h.codeScope (pc + 10) (by simp)).2.2 h.fetch10 h.misa pc3 h.aligned10
  have f14 := fetch_from_initial_frame h.platform frame4 (pc + 14) 0x80a3 0x0055
    (h.codeScope (pc + 14) (by simp)).1
    (h.codeScope (pc + 14) (by simp)).2.1
    (h.codeScope (pc + 14) (by simp)).2.2 h.fetch14 h.misa pc4 h.aligned14
  have f18 := fetch_from_initial_frame h.platform frame5 (pc + 18) 0x8123 0x00c5
    (h.codeScope (pc + 18) (by simp)).1
    (h.codeScope (pc + 18) (by simp)).2.1
    (h.codeScope (pc + 18) (by simp)).2.2 h.fetch18 h.misa pc5 h.aligned18
  have f22 := fetch_from_initial_frame h.platform frame6 (pc + 22) 0x4501 0x8082
    (h.codeScope (pc + 22) (by simp)).1
    (h.codeScope (pc + 22) (by simp)).2.1
    (h.codeScope (pc + 22) (by simp)).2.2 h.fetch22 h.misa pc6 h.aligned22
  have w0 := write_grant_at_stage s s2 h.platform _ physical0 (pc + 10) frame2 h.write0
  have w1 := write_grant_at_stage s s4 h.platform _ physical1 (pc + 18) frame4 h.write1
  have w2 := write_grant_at_stage s s5 h.platform _ physical2 (pc + 22) frame5 h.write2
  have p3 := three_instruction_prefix s pc value output physical0 (first_steps h).2 h.outputReg
    (by simpa [isRVC, s2] using f6)
    (landing_disabled_of_frame frame2 h.misa h.supervisor h.machine h.privilege) w0
  have p4 := four_instruction_prefix s pc value physical0 p3
    (by simpa [isRVC, s3] using f10)
    (landing_disabled_of_frame frame3 h.misa h.supervisor h.machine h.privilege)
  have p5 := five_instruction_prefix s pc value output physical0 physical1 p4 h.outputReg
    (by simpa [isRVC, s4] using f14)
    (landing_disabled_of_frame frame4 h.misa h.supervisor h.machine h.privilege) w1
  have p6 := six_instruction_prefix s pc value output physical0 physical1 physical2 p5 h.outputReg
    (by simpa [isRVC, s5] using f18)
    (landing_disabled_of_frame frame5 h.misa h.supervisor h.machine h.privilege) w2
  have p7 := seven_instruction_prefix s pc value physical0 physical1 physical2 p6
    (by simpa [isRVC, s6] using f22) (zca_of_frame frame6 h.misa)
  have p8 := return_from_entry_grants s h.platform pc value physical0 physical1 physical2 target lastHigh p7
    h.link h.targetAligned h.sep0 h.sep1 h.sep2 h.misa h.supervisor h.machine h.privilege h.aligned24
    (h.codeScope (pc + 24) (by simp)).1
    (h.codeScope (pc + 24) (by simp)).2.1
    (h.codeScope (pc + 24) (by simp)).2.2 (initialFetchGranules_to_fetchGranules h.fetch24)

  exact ⟨p3, p4, p5, p6, p7, p8⟩

theorem whole_call {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s : Machine} {pc input output physical0 physical1 physical2 target : Address}
    {firstHigh lastHigh : BitVec 16} {status : BitVec 64} {mode : SATPMode}
    (h : Entry mapping footprint scope s pc input output physical0 physical1 physical2 target
      firstHigh lastHigh status mode) :
    (retireSteps 8).run s = .ok true
      (afterReturn s pc (mappedBytes mapping input 8) physical0 physical1 physical2 target) :=
  (later_prefixes h).2.2.2.2.2

end Quic.Put24.RISCV64Entry
