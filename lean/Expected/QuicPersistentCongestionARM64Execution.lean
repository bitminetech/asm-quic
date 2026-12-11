import Expected.QuicPersistentCongestionARM64
import Expected.QuicPersistentCongestionReference
import Requirements.QuicCCLost

namespace Quic.PersistentCongestion.ARM64

open Arm64
open Quic.CCLost (Apart AlignedExtent connectionSize relativeAddress)

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := relativeAddress base (4 * i.val)
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

def conn (s : State) : Word := s.readReg64 (.gpr 0)
def spanPtr (s : State) : Word := s.readReg64 (.gpr 1)

def observe (s : State) (i : Instr) : Quic.CCLost.TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr r) off) => some (s.readReg64 (.gpr r) + off, 8)
    | _ => none,
    match i with
    | .str .X64 _ (.Offset (.gpr r) off) => some (s.readReg64 (.gpr r) + off, 8)
    | _ => none)

inductive Fetched (prog : Program) : State → List Quic.CCLost.TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List Quic.CCLost.TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observe s i :: trace) u

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 (.gpr 30)).toNat % 4 = 0
  code : (Quic.Baseline.Region.mk base 108).Valid
  state : AlignedExtent (conn s) connectionSize
  span : AlignedExtent (spanPtr s) 8
  separateCode : Apart (conn s) connectionSize base 108
  separateSpan : Apart (conn s) connectionSize (spanPtr s) 8
  readSpan : s.mem.canRead (spanPtr s) 8 = true
  readLatest : s.mem.canRead (conn s + 0x8d0) 8 = true
  readSmooth : s.mem.canRead (conn s + 0x8e0) 8 = true
  readVariance : s.mem.canRead (conn s + 0x8e8) 8 = true
  readDelay : s.mem.canRead (conn s + 0x830) 8 = true
  writeWindow : s.mem.canWrite (conn s + 0x8b8) 8 = true
  writeRecovery : s.mem.canWrite (conn s + 0x8c8) 8 = true
  writeMinimum : s.mem.canWrite (conn s + 0x8d8) 8 = true

def before (s : State) : RecoveryState :=
  let read (off : Word) := s.mem.read64 (conn s + off)
  ⟨read 0x8f0, read 0x8e0, read 0x8e8, read 0x830, read 0x8d0,
   read 0x8d8, read 0x8c8, read 0x8b8, read 0x8c0⟩

def referenceMemory (s : State) : Memory :=
  if (before s).duration < (s.mem.read64 (spanPtr s)).toNat then
    ((s.mem.write64 (conn s + 0x8b8) 2400).write64 (conn s + 0x8c8) 0).write64
      (conn s + 0x8d8) (before s).latestRTT
  else s.mem

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ conn t = status ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 2 → r ≠ 3 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def VarianceOverflowExpected : Prop :=
  ∀ base s, Entry base s → (before s).variance >>> 62 ≠ 0 →
    ∃ t trace, Fetched (program base) s trace t ∧ t.mem = s.mem ∧
      NormalReturn s t ∧ trace.length ≤ 5

def ExecutionExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t trace, Fetched (program base) s trace t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ trace.length ≤ 27

end Quic.PersistentCongestion.ARM64
