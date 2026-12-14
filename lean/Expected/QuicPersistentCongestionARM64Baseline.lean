import Expected.QuicPersistentCongestionBaseline
import Expected.QuicPersistentCongestionARM64Execution

namespace Quic.PersistentCongestion.Linked

open scoped Classical

open Quic.CCLost (Apart connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)

def ARMExpected (p : Profile) : Prop :=
  ∀ (l : Load p) (s : Arm64.State) (history : List Packet),
    ARM64.Entry l.actualEntry s →
    CallerImage l s.mem.read8 (ARM64.conn s) →
    s.readReg64 (.gpr 30) = returnPC l →
    ExactSummary (ARM64.before s) history (s.mem.read64 (ARM64.spanPtr s)) →
    l.actualCall + callDisplacement p = l.actualEntry ∧
    ∃ t trace, ARM64.Fetched (ARM64.program l.actualEntry) s trace t ∧ ARM64.NormalReturn s t ∧
      t.pc = returnPC l ∧ trace.length ≤ 27 ∧
      t.mem = if (ARM64.before s).establishes history then
        ((s.mem.write64 (ARM64.conn s + 0x8b8) 2400).write64
          (ARM64.conn s + 0x8c8) 0).write64 (ARM64.conn s + 0x8d8) (ARM64.before s).latestRTT
      else s.mem

end Quic.PersistentCongestion.Linked

namespace Quic.PersistentCongestion

open Quic.CCLost (relativeAddress TraceEvent)

def ARM64.addresses (base : Word) (s : Arm64.State) : Addresses := ⟨base, conn s, spanPtr s, 0⟩

def ARM64.observations (base : Word) (s : Arm64.State) : List TraceEvent :=
  trace .arm (addresses base s) (controls (before s) (s.mem.read64 (spanPtr s)))

def ARM64.ObservedExecution : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched (program base) s (observations base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (observations base s).length ≤ 27

end Quic.PersistentCongestion

namespace Quic.PersistentCongestion.Baseline

open Quic.CCLost (AlignedExtent Apart TraceEvent connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)
open Quic.Baseline (Region)

def ARMFrame : Prop :=
  ∀ base (s t : Arm64.State), ARM64.Entry base s → t.mem = ARM64.referenceMemory s →
    ∀ addr, untouched (ARM64.conn s) addr → t.mem.cells addr = s.mem.cells addr

def ARMDeterminism : Prop :=
  ∀ base s a b t u, ARM64.Fetched (ARM64.program base) s a t →
    ARM64.Fetched (ARM64.program base) s b u → a.length = b.length → a = b ∧ t = u

def ARMCapacity : Prop :=
  ∀ base s, ARM64.Entry base s → validExtents .arm (ARM64.addresses base s) ∧
    Partition .arm (ARM64.addresses base s)

def ARMResult : Prop :=
  ∀ base s t, ARM64.Entry base s → ARM64.Fetched (ARM64.program base) s (ARM64.observations base s) t →
    t.mem = ARM64.referenceMemory s ∧ ARM64.NormalReturn s t

def ARMRollback : Prop :=
  ∀ base s t, ARM64.Entry base s → ARM64.Fetched (ARM64.program base) s (ARM64.observations base s) t →
    ¬ (ARM64.before s).duration < (s.mem.read64 (ARM64.spanPtr s)).toNat → t.mem = s.mem

def ARMEffects : Prop :=
  ∀ instr ∈ ARM64.instructions,
    match instr with
    | .ldr .. | .str .. | .bitfield .. | .moveWide .. | .addSubShift .. | .condSelect ..
    | .bCond .. | .cbz .. | .ret .. => True
    | _ => False

def armClaims (p : Profile) : CoreClaims :=
  ⟨ARM64.words.flatMap fun w => (Arm64.Program.wordToBytesLE w).map (UInt8.ofNat ∘ BitVec.toNat),
    ARMResult, ARMCapacity, ARMRollback, ARMFrame, ARM64.ObservedExecution,
    ARMDeterminism, ARMEffects, Linked.ARMExpected p⟩

def LinuxARMExpected : Prop := Quic.Baseline.Equal (requirements (armClaims .linuxArm))
def WindowsARMExpected : Prop := Quic.Baseline.Equal (requirements (armClaims .windowsArm))
def MacosARMExpected : Prop := Quic.Baseline.Equal (requirements (armClaims .macosArm))

end Quic.PersistentCongestion.Baseline
