import Proofs.QuicStreamCreditRISCV64Scalar

noncomputable section
namespace Quic.StreamCredit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def update (b : Baseline.Address) (m : RAMMachine) (i n : Nat)
    (reg : Register) (v : RegisterType reg) : RAMMachine :=
  retired (put (staged b m i n) reg v) (address b (i+n))

theorem Frame.update {s : Guest} {m : RAMMachine} (fr : Frame s m) (b : Baseline.Address)
    (i n : Nat) (reg : Register) (v : RegisterType reg)
    (scratch : ScratchRegister reg) (away11 : Register.x11 ≠ reg) (away12 : Register.x12 ≠ reg) :
    Frame s (update b m i n reg v) := ((fr.next _).afterPut reg v scratch away11 away12).pc _

theorem Frame.jump {s : Guest} {m : RAMMachine} (fr : Frame s m) (b : Baseline.Address) (i : Nat) :
    Frame s (jump b m i) := (fr.next _).pc _

macro "credit_regs" : tactic => `(tactic|
  (simp (config := {zetaDelta := true, failIfUnchanged := false}) only [update, retired, staged, jump, regsPatch]
   repeat first | rw [regsPatch] | rw [read_put_other _ _ _ _ (by decide)] | rw [read_put]
   try (first | assumption | rfl)))

macro "credit_frame" : tactic => `(tactic|
  (first
   | apply Frame.update <;> first | assumption | simp [ScratchRegister] | decide
   | apply Frame.jump <;> assumption))

macro "credit_observe" : tactic => `(tactic|
  (have readPC : (get_arch_pc ()).run _ = .ok _ _ := run_read _ .PC _ (by credit_regs)
   simp only [observed, run_bind, run_map, readPC, run_pure, plain]))

def guardTrace (b : Baseline.Address) (buf : Buffers) (flags : Word) : List Access :=
  [plain b 0 2, plain b 2 4, readAt b 6 4 (address buf.stream streamFlagsOffset),
    plain b 10 4, plain b 14 4] ++
    if flags &&& receiveDone = 0 then
      [readAt b 18 4 (address buf.stream streamFinalOffset), plain b 22 4]
    else []

def guardDest (flags final : Word) : Nat :=
  if flags &&& receiveDone = 0 ∧ final = noFinal then 26 else 76

theorem guard {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    let p := publicKey l s
    ∃ t, Executes (guardTrace p.entry p.buffers p.state.stream.flags) s.machine t ∧
      t.regs.get? .PC = some (address p.entry (guardDest p.state.stream.flags p.state.streamFinal)) ∧
      t.regs.get? .x13 = some maxWord ∧ t.regs.get? .x5 = some p.state.stream.flags ∧
      t.regs.get? .x10 = some p.buffers.config ∧ Frame s t ∧ t.mem = s.machine.mem := by
  intro p
  let b := l.actualEntry
  let flags := p.state.stream.flags
  let final := p.state.streamFinal
  have f0 : Frame s s.machine := ⟨frame_refl _ _, rfl, rfl⟩
  have p0 : s.machine.regs.get? .PC = some (address b 0) := by simpa [address, b] using e.atPC
  let q1 := update b s.machine 0 2 .x17 noFinal
  have w0 : Executes [plain b 0 2] s.machine q1 := by
    apply step_value e f0 0 2 (by decide) (by decide) p0 (.ITYPE (-1,r 0,r 17,.ADDI))
      rfl .x17 noFinal (by decide)
    · have readPC : (get_arch_pc ()).run s.machine = .ok (address b 0) s.machine := run_read _ _ _ p0
      simp [observed, run_map, readPC, plain, b]
    · simp only [scalar, execute_ITYPE, run_bind, run_pure, read0, RETIRE_SUCCESS]
      rfl
  have f1 : Frame s q1 := by credit_frame
  let q2 := update b q1 2 4 .x13 maxWord
  have p1 : q1.regs.get? .PC = some (address b 2) := by credit_regs
  have w1 : Executes [plain b 2 4] q1 q2 := by
    apply step_value e f1 2 4 (by decide) (by decide) p1 (.SHIFTIOP (2,r 17,r 13,.SRLI))
      rfl .x13 maxWord (by decide)
    · have readPC : (get_arch_pc ()).run q1 = .ok (address b 2) q1 := run_read _ _ _ p1
      simp [observed, run_map, readPC, plain, b]
    · have h := read17 (read_staged (b := l.actualEntry) (i := 2) (n := 4)
        (show q1.regs.get? .x17 = some noFinal by credit_regs) (by decide))
      simp only [scalar, execute_SHIFTIOP, run_bind, run_pure, h, RETIRE_SUCCESS]
      rfl
  have f2 : Frame s q2 := by credit_frame
  let q3 := update b q2 6 4 .x5 flags
  have ptr2 : q2.regs.get? .x12 = some s.buffers.stream := f2.2.2.symm.trans e.atStream
  have w2 : Executes [readAt b 6 4 (address p.buffers.stream streamFlagsOffset)] q2 q3 := by
    apply loadStep e f2 6 (by decide) (by decide) (by credit_regs)
      (r 12) (r 5) 48 .x5 (by decide) (address p.buffers.stream streamFlagsOffset) s.buffers.stream rfl (by simp [p, publicKey, readAddresses]) (wordUnchanged_of_mem rfl) rfl
      (read12 ptr2) (read12 (read_staged ptr2 (by decide))) flags
    rfl
  have f3 : Frame s q3 := by credit_frame
  let q4 := update b q3 10 4 .x6 (flags &&& receiveDone)
  have p3 : q3.regs.get? .PC = some (address b 10) := by credit_regs
  have w3 : Executes [plain b 10 4] q3 q4 := by
    apply step_value e f3 10 4 (by decide) (by decide) p3 (.ITYPE (256,r 5,r 6,.ANDI))
      rfl .x6 (flags &&& receiveDone) (by decide)
    · have readPC : (get_arch_pc ()).run q3 = .ok (address b 10) q3 := run_read _ _ _ p3
      simp [observed, run_map, readPC, plain, b]
    · have h := read5 (read_staged (b := l.actualEntry) (i := 10) (n := 4)
        (show q3.regs.get? .x5 = some flags by credit_regs) (by decide))
      simp only [scalar, execute_ITYPE, run_bind, run_pure, h, RETIRE_SUCCESS]
      rfl
  have f4 : Frame s q4 := by credit_frame
  let q5 := jump b q4 (if flags &&& receiveDone = 0 then 18 else 76)
  have w4 : Executes [plain b 14 4] q4 q5 := by
    have left := read6 (read_staged (b := l.actualEntry) (i := 14) (n := 4)
      (show q4.regs.get? .x6 = some (flags &&& receiveDone) by credit_regs) (by decide))
    have run := branchStep e f4 14 76 (by decide) (by decide) (by decide) (by credit_regs)
      62 (by exact address_add b 14 62) .BNE (by simp) (r 6) (r 0) _ _ rfl left (read0 _)
    by_cases h : flags &&& receiveDone = 0
    · simpa only [q5, branchCond, h, bne_self_eq_false, Bool.false_eq_true, if_false, if_true] using run
    · have bit : (flags &&& receiveDone == 0) = false := by simpa using h
      simpa only [q5, branchCond, bne, bit, Bool.not_false, h, if_true, if_false] using run
  have f5 : Frame s q5 := f4.jump _ _
  have front := append w0 (append w1 (append w2 (append w3 w4)))
  by_cases h : flags &&& receiveDone = 0
  · let q6 := update b q5 18 4 .x6 final
    have ptr5 : q5.regs.get? .x12 = some s.buffers.stream := f5.2.2.symm.trans e.atStream
    have w5 : Executes [readAt b 18 4 (address p.buffers.stream streamFinalOffset)] q5 q6 := by
      have pc5 : q5.regs.get? .PC = some (address b 18) := by simp only [q5, h, if_true]; credit_regs
      apply loadStep e f5 18 (by decide) (by decide) pc5 (r 12) (r 6) 328 .x6 (by decide)
        (address p.buffers.stream streamFinalOffset) s.buffers.stream rfl (by simp [p, publicKey, readAddresses]) (wordUnchanged_of_mem rfl) rfl
        (read12 ptr5) (read12 (read_staged ptr5 (by decide))) final
      rfl
    have f6 : Frame s q6 := by credit_frame
    let t := jump b q6 (guardDest flags final)
    have w6 : Executes [plain b 22 4] q6 t := by
      have left := read6 (read_staged (b := l.actualEntry) (i := 22) (n := 4)
        (show q6.regs.get? .x6 = some final by credit_regs) (by decide))
      have right := read17 (read_staged (b := l.actualEntry) (i := 22) (n := 4)
        (show q6.regs.get? .x17 = some noFinal by credit_regs) (by decide))
      have run := branchStep e f6 22 76 (by decide) (by decide) (by decide) (by credit_regs)
        54 (by exact address_add b 22 54) .BNE (by simp) (r 6) (r 17) _ _ rfl left right
      by_cases hf : final = noFinal
      · simpa only [t, guardDest, branchCond, hf, bne_self_eq_false, Bool.false_eq_true,
          if_false, h, and_self, if_true] using run
      · have bit : (final == noFinal) = false := by simpa using hf
        simpa only [t, guardDest, branchCond, bne, bit, Bool.not_false,
          if_true, h, hf, and_false, if_false] using run
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simpa only [guardTrace, show p.state.stream.flags = flags from rfl, if_pos h, List.append_assoc, List.cons_append, List.nil_append]
        using append front (append w5 w6)
    · credit_regs
    · credit_regs
    · credit_regs
    · have input := e.atConfig
      credit_regs
    · exact f6.jump _ _
  · refine ⟨q5, ?_, ?_, ?_, ?_, ?_, f5, rfl⟩
    · simpa only [guardTrace, show p.state.stream.flags = flags from rfl, if_neg h, List.append_nil] using front
    · simp only [q5, guardDest, show p.state.stream.flags = flags from rfl, show p.state.streamFinal = final from rfl, h, false_and, if_false]
      credit_regs
    · credit_regs
    · credit_regs
    · have input := e.atConfig
      credit_regs

end Quic.StreamCredit.RISCV64
