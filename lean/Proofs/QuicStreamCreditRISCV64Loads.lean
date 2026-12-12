import Proofs.QuicStreamCreditRISCV64Math

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def Side.start : Side → Nat
  | .stream => 26
  | .connection => 76

def Side.windowOffset : Side → Nat
  | .stream => configStreamOffset
  | .connection => configConnectionOffset

def Side.doneOffset : Side → Nat
  | .stream => streamDoneOffset
  | .connection => connectionDoneOffset

def Side.maxOffset : Side → Nat
  | .stream => streamMaxOffset
  | .connection => connectionMaxOffset

def Side.flagOffset : Side → Nat
  | .stream => streamFlagsOffset
  | .connection => connectionFlagsOffset

def Side.slot (d : Side) (b : Buffers) : Baseline.Address :=
  match d with
  | .stream => b.stream
  | .connection => b.connection

def Side.flag : Side → Word
  | .stream => maxStreamData
  | .connection => maxData

def Side.doneAddress (d : Side) (b : Buffers) : Baseline.Address := address (d.slot b) d.doneOffset
def Side.maxAddress (d : Side) (b : Buffers) : Baseline.Address := address (d.slot b) d.maxOffset
def Side.flagAddress (d : Side) (b : Buffers) : Baseline.Address := address (d.slot b) d.flagOffset

def Side.window (d : Side) (s : Guest) : Word :=
  mappedBytes s.mapping (address s.buffers.config d.windowOffset) 8

def Side.credit (d : Side) (s : Guest) : Credit :=
  ⟨mappedBytes s.mapping (d.doneAddress s.buffers) 8,
    mappedBytes s.mapping (d.maxAddress s.buffers) 8, mappedBytes s.mapping (d.flagAddress s.buffers) 8⟩

def Side.loadTrace (d : Side) (b : Baseline.Address) (buf : Buffers) : List Access :=
  [readAt b d.start 4 (address buf.config d.windowOffset)] ++
    (match d with | .stream => [] | .connection => [plain b 80 4]) ++
    [readAt b (d.math-8) 4 (d.doneAddress buf), readAt b (d.math-4) 4 (d.maxAddress buf)]

theorem windowReadable (d : Side) (b : Buffers) : address b.config d.windowOffset ∈ readAddresses b := by
  cases d <;> simp [Side.windowOffset, readAddresses]

theorem doneReadable (d : Side) (b : Buffers) : d.doneAddress b ∈ readAddresses b := by
  cases d <;> simp [Side.doneAddress, Side.doneOffset, Side.slot, readAddresses]

theorem maxWritable (d : Side) (b : Buffers) : d.maxAddress b ∈ writeAddresses b := by
  cases d <;> simp [Side.maxAddress, Side.maxOffset, Side.slot, writeAddresses]

theorem flagWritable (d : Side) (b : Buffers) : d.flagAddress b ∈ writeAddresses b := by
  cases d <;> simp [Side.flagAddress, Side.flagOffset, Side.slot, writeAddresses]

def Side.biased (d : Side) (b : Buffers) : Baseline.Address :=
  match d with
  | .stream => b.stream
  | .connection => address b.connection 2040

def Side.baseReg : Side → regidx
  | .stream => r 12
  | .connection => r 17

def Side.doneImm : Side → BitVec 12
  | .stream => 312
  | .connection => 104

def Side.maxImm : Side → BitVec 12
  | .stream => 336
  | .connection => 88

theorem doneLocation (d : Side) (b : Buffers) :
    d.biased b + sign_extend (m := 64) d.doneImm = d.doneAddress b := by
  cases d
  · rfl
  · exact address_add _ 2040 104

theorem maxLocation (d : Side) (b : Buffers) :
    d.biased b + sign_extend (m := 64) d.maxImm = d.maxAddress b := by
  cases d
  · rfl
  · exact address_add _ 2040 88

structure LoadAfter (l : Load .linuxRV) (s : Guest) (m t : RAMMachine) (d : Side) : Prop where
  path : Executes (d.loadTrace l.actualEntry s.buffers) m t
  frame : Frame s t
  pc : t.regs.get? .PC = some (address l.actualEntry d.math)
  win : t.regs.get? .x6 = some (d.window s)
  done : t.regs.get? .x7 = some (d.credit s).consumed
  limit : t.regs.get? .x14 = some (d.credit s).advertised
  cap : t.regs.get? .x13 = m.regs.get? .x13
  bias : d = .connection → t.regs.get? .x17 = some (d.biased s.buffers)
  flags : t.regs.get? .x5 = m.regs.get? .x5
  cfg : t.regs.get? .x10 = m.regs.get? .x10
  mem : t.mem = m.mem

theorem loadBlock {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (d : Side)
    {m : RAMMachine} (fm : Frame s m)
    (pc : m.regs.get? .PC = some (address l.actualEntry d.start))
    (cfg : m.regs.get? .x10 = some s.buffers.config)
    (winSafe : WordUnchanged s m (address s.buffers.config d.windowOffset))
    (doneSafe : WordUnchanged s m (d.doneAddress s.buffers))
    (maxSafe : WordUnchanged s m (d.maxAddress s.buffers)) :
    ∃ t, LoadAfter l s m t d := by
  let loc := address s.buffers.config d.windowOffset
  let q1 := update l.actualEntry m d.start 4 .x6 (d.window s)
  have w0 : Executes [readAt l.actualEntry d.start 4 loc] m q1 := by
    apply loadStep e fm d.start (by cases d <;> decide) (by cases d <;> decide) pc
      (r 10) (r 6) (BitVec.ofNat 12 d.windowOffset) .x6 (by decide) loc s.buffers.config
      (by cases d <;> rfl) (windowReadable d s.buffers) winSafe (by cases d <;> rfl)
      (read10 cfg) (read10 (read_staged cfg (by decide))) (d.window s)
    rfl
  have f1 : Frame s q1 := by credit_frame
  let q2 := match d with
    | .stream => q1
    | .connection => update l.actualEntry q1 80 4 .x17 (d.biased s.buffers)
  have moveBase : Executes (match d with | .stream => [] | .connection => [plain l.actualEntry 80 4]) q1 q2 := by
    cases d
    · exact .stop _
    · have p1 : q1.regs.get? .PC = some (address l.actualEntry 80) := by credit_regs
      apply step_value e f1 80 4 (by decide) (by decide) p1 (.ITYPE (2040,r 11,r 17,.ADDI))
        rfl .x17 (address s.buffers.connection 2040) (by decide)
      · have rd : (get_arch_pc ()).run q1 = .ok (address l.actualEntry 80) q1 := run_read _ _ _ p1
        simp [observed, run_map, rd, plain]
      · have ptr : q1.regs.get? .x11 = some s.buffers.connection := f1.2.1.symm.trans e.atConnection
        have h := read11 (read_staged (b := l.actualEntry) (i := 80) (n := 4) ptr (by decide))
        simp only [scalar, execute_ITYPE, run_bind, h, run_pure, RETIRE_SUCCESS]
        rfl
  have f2 : Frame s q2 := by cases d <;> first | exact f1 | credit_frame
  have p2 : q2.regs.get? .PC = some (address l.actualEntry (d.math-8)) := by cases d <;> credit_regs
  have bias (h : d = .connection) : q2.regs.get? .x17 = some (d.biased s.buffers) := by
    subst d; credit_regs
  have readBase : (rX_bits d.baseReg).run q2 = .ok (d.biased s.buffers) q2 := by
    cases d
    · exact read12 (f2.2.2.symm.trans e.atStream)
    · exact read17 (bias rfl)
  let q3 := update l.actualEntry q2 (d.math-8) 4 .x7 (d.credit s).consumed
  have w2 : Executes [readAt l.actualEntry (d.math-8) 4 (d.doneAddress s.buffers)] q2 q3 := by
    apply loadStep e f2 (d.math-8) (by cases d <;> decide) (by cases d <;> decide) p2
      d.baseReg (r 7) d.doneImm .x7 (by decide) _ (d.biased s.buffers) (doneLocation d _)
      (doneReadable d _) (by cases d <;> exact doneSafe) (by cases d <;> rfl) readBase _ (d.credit s).consumed
    · rfl
    · cases d
      · exact read12 (read_staged (f2.2.2.symm.trans e.atStream) (by decide))
      · exact read17 (read_staged (bias rfl) (by decide))
  have f3 : Frame s q3 := by credit_frame
  let q4 := update l.actualEntry q3 (d.math-4) 4 .x14 (d.credit s).advertised
  have p3 : q3.regs.get? .PC = some (address l.actualEntry (d.math-4)) := by cases d <;> credit_regs
  have readBase3 : (rX_bits d.baseReg).run q3 = .ok (d.biased s.buffers) q3 := by
    cases d
    · exact read12 (f3.2.2.symm.trans e.atStream)
    · apply read17
      have h := bias rfl
      credit_regs
  have w3 : Executes [readAt l.actualEntry (d.math-4) 4 (d.maxAddress s.buffers)] q3 q4 := by
    apply loadStep e f3 (d.math-4) (by cases d <;> decide) (by cases d <;> decide) p3
      d.baseReg (r 14) d.maxImm .x14 (by decide) _ (d.biased s.buffers) (maxLocation d _)
      (writeInRead _ _ (maxWritable d _)) (by cases d <;> exact maxSafe) (by cases d <;> rfl) readBase3 _ (d.credit s).advertised
    · rfl
    · cases d
      · exact read12 (read_staged (f3.2.2.symm.trans e.atStream) (by decide))
      · apply read17
        have h := bias rfl
        credit_regs
  have f4 : Frame s q4 := by credit_frame
  refine ⟨q4, ?_, f4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases d <;> simpa only [Side.loadTrace, loc, List.append_assoc, List.cons_append, List.nil_append]
      using append w0 (append moveBase (append w2 w3))
  · cases d <;> credit_regs
  · cases d <;> credit_regs
  · credit_regs
  · credit_regs
  · cases d <;> credit_regs
  · intro eq
    subst d
    credit_regs
  · cases d <;> credit_regs
  · cases d <;> credit_regs
  · cases d <;> rfl

end Quic.StreamCredit.RISCV64
