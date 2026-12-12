import Proofs.QuicStreamCreditRISCV64Memory

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def wrote (s : Guest) (b : Baseline.Address) (m : RAMMachine) (i : Nat)
    (p v : Word) : RAMMachine := retired (patch s (staged b m i 4) p v) (address b (i+4))

theorem Frame.wrote {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Frame s m) (i : Nat) (p v : Word) (which : p ∈ writeAddresses s.buffers) :
    Frame s (wrote s l.actualEntry m i p v) :=
  ((fr.next _).patch e p v which).pc _

def Side.commitTrace (d : Side) (b : Baseline.Address) (buf : Buffers) : List Access :=
  [writeAt b (d.math+24) 4 (d.maxAddress buf)] ++
    match d with
    | .stream => [plain b 66 2, plain b 68 4, writeAt b 72 4 (d.flagAddress buf)]
    | .connection => [readAt b 120 4 (d.flagAddress buf), plain b 124 4, writeAt b 128 4 (d.flagAddress buf)]

def Side.commitMemory (d : Side) (s : Guest) (m : RAMMachine) (value flags : Word) : RAMMachine :=
  patch s (patch s m (d.maxAddress s.buffers) value) (d.flagAddress s.buffers) (flags ||| d.flag)

structure CommitAfter (l : Load .linuxRV) (s : Guest) (m t : RAMMachine)
    (d : Side) (value flags : Word) : Prop where
  path : Executes (d.commitTrace l.actualEntry s.buffers) m t
  frame : Frame s t
  pc : t.regs.get? .PC = some (address l.actualEntry d.skip)
  cap : t.regs.get? .x13 = m.regs.get? .x13
  cfg : t.regs.get? .x10 = m.regs.get? .x10
  memory : t.mem = (d.commitMemory s m value flags).mem

theorem commitBlock {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (d : Side)
    {m : RAMMachine} (fm : Frame s m)
    (pc : m.regs.get? .PC = some (address l.actualEntry (d.math+24))) (value : Word)
    (rv : m.regs.get? .x7 = some value)
    (flagReg : d = .stream → m.regs.get? .x5 = some (d.credit s).flags)
    (biased : d = .connection → m.regs.get? .x17 = some (d.biased s.buffers))
    (flagSafe : WordUnchanged s m (d.flagAddress s.buffers)) :
    ∃ t, CommitAfter l s m t d value (d.credit s).flags := by
  let b := l.actualEntry
  let i := d.math+24
  let flags := (d.credit s).flags
  let updated := flags ||| d.flag
  let q1 := wrote s b m i (d.maxAddress s.buffers) value
  have readBase : (rX_bits d.baseReg).run m = .ok (d.biased s.buffers) m := by
    cases d
    · exact read12 (fm.2.2.symm.trans e.atStream)
    · exact read17 (biased rfl)
  have sBase : (rX_bits d.baseReg).run (staged l.actualEntry m i 4) =
      .ok (d.biased s.buffers) (staged l.actualEntry m i 4) := by
    cases d
    · exact read12 (read_staged (fm.2.2.symm.trans e.atStream) (by decide))
    · exact read17 (read_staged (biased rfl) (by decide))
  have w0 : Executes [writeAt b i 4 (d.maxAddress s.buffers)] m q1 := by
    exact storeStep e fm i (by cases d <;> decide) (by cases d <;> decide) pc
      (r 7) d.baseReg d.maxImm _ _ value (maxLocation d _) (maxWritable d _)
      (by cases d <;> rfl) readBase sBase (read7 (read_staged rv (by decide)))
  have f1 : Frame s q1 := fm.wrote e i _ _ (maxWritable d _)
  have p1 : q1.regs.get? .PC = some (address l.actualEntry (i+4)) := read_put _ _ _
  cases d
  · let q2 := update b q1 66 2 .x17 maxStreamData
    have w1 : Executes [plain b 66 2] q1 q2 := by
      apply step_value e f1 66 2 (by decide) (by decide) p1 (.UTYPE (1,r 17,.LUI))
        rfl .x17 maxStreamData (by decide)
      · have rd : (get_arch_pc ()).run q1 = .ok (address l.actualEntry 66) q1 := run_read _ _ _ p1
        simp [observed, run_map, rd, plain]
      · rfl
    have f2 : Frame s q2 := by credit_frame
    let q3 := update b q2 68 4 .x5 updated
    have w2 : Executes [plain b 68 4] q2 q3 := by
      have p2 : q2.regs.get? .PC = some (address l.actualEntry 68) := by credit_regs
      apply step_value e f2 68 4 (by decide) (by decide) p2 (.RTYPE (r 17,r 5,r 5,.OR))
        rfl .x5 updated (by decide)
      · have rd : (get_arch_pc ()).run q2 = .ok (address l.actualEntry 68) q2 := run_read _ _ _ p2
        simp [observed, run_map, rd, plain]
      · have held : m.regs.get? .x5 = some flags := flagReg rfl
        have lhs := read5 (read_staged (b := l.actualEntry) (i := 68) (n := 4)
          (show q2.regs.get? .x5 = some flags by simp only [q2, q1, wrote, patch]; credit_regs) (by decide))
        have rhs := read17 (read_staged (b := l.actualEntry) (i := 68) (n := 4)
          (show q2.regs.get? .x17 = some maxStreamData by credit_regs) (by decide))
        simp only [scalar, execute_RTYPE, run_bind, lhs, rhs, run_pure, RETIRE_SUCCESS]
        rfl
    have f3 : Frame s q3 := by credit_frame
    let t := wrote s b q3 72 (Side.stream.flagAddress s.buffers) updated
    have w3 : Executes [writeAt b 72 4 (Side.stream.flagAddress s.buffers)] q3 t := by
      have ptr := f3.2.2.symm.trans e.atStream
      exact storeStep e f3 72 (by decide) (by decide) (by credit_regs) (r 5) (r 12) 48
        _ _ updated rfl (flagWritable .stream _) rfl (read12 ptr) (read12 (read_staged ptr (by decide)))
        (read5 (read_staged (by credit_regs) (by decide)))
    refine ⟨t, ?_, f3.wrote e 72 _ _ (flagWritable .stream _), read_put _ _ _, ?_, ?_, ?_⟩
    · exact append w0 (append w1 (append w2 w3))
    · simp only [t, q3, q2, q1, wrote, patch]; credit_regs
    · simp only [t, q3, q2, q1, wrote, patch]; credit_regs
    · rfl
  · have safe1 : WordUnchanged s q1 (Side.connection.flagAddress s.buffers) :=
      patch_keeps_word e _ (maxWritable .connection _)
        (flagApartMax e.geometry .connection) flagSafe
    let q2 := update b q1 120 4 .x5 flags
    have w1 : Executes [readAt b 120 4 (Side.connection.flagAddress s.buffers)] q1 q2 := by
      have ptr := f1.2.1.symm.trans e.atConnection
      exact loadStep e f1 120 (by decide) (by decide) p1
        (r 11) (r 5) 72 .x5 (by decide) _ _ rfl (writeInRead _ _ (flagWritable .connection _))
        safe1 rfl (read11 ptr) (read11 (read_staged ptr (by decide))) flags rfl
    have f2 : Frame s q2 := by credit_frame
    let q3 := update b q2 124 4 .x5 updated
    have w2 : Executes [plain b 124 4] q2 q3 := by
      have p2 : q2.regs.get? .PC = some (address l.actualEntry 124) := by credit_regs
      apply step_value e f2 124 4 (by decide) (by decide) p2 (.ITYPE (128,r 5,r 5,.ORI))
        rfl .x5 updated (by decide)
      · have rd : (get_arch_pc ()).run q2 = .ok (address l.actualEntry 124) q2 := run_read _ _ _ p2
        simp [observed, run_map, rd, plain]
      · have rd := read5 (read_staged (b := l.actualEntry) (i := 124) (n := 4)
          (show q2.regs.get? .x5 = some flags by credit_regs) (by decide))
        simp only [scalar, execute_ITYPE, run_bind, rd, run_pure, RETIRE_SUCCESS]
        rfl
    have f3 : Frame s q3 := by credit_frame
    let t := wrote s b q3 128 (Side.connection.flagAddress s.buffers) updated
    have w3 : Executes [writeAt b 128 4 (Side.connection.flagAddress s.buffers)] q3 t := by
      have ptr := f3.2.1.symm.trans e.atConnection
      exact storeStep e f3 128 (by decide) (by decide) (by credit_regs) (r 5) (r 11) 72
        _ _ updated rfl (flagWritable .connection _) rfl (read11 ptr) (read11 (read_staged ptr (by decide)))
        (read5 (read_staged (by credit_regs) (by decide)))
    refine ⟨t, ?_, f3.wrote e 128 _ _ (flagWritable .connection _), read_put _ _ _, ?_, ?_, ?_⟩
    · exact append w0 (append w1 (append w2 w3))
    · simp only [t, q3, q2, q1, wrote, patch]; credit_regs
    · simp only [t, q3, q2, q1, wrote, patch]; credit_regs
    · rfl

end Quic.StreamCredit.RISCV64
