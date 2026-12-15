import Expected.QuicPersistentCongestionBaseline
import Expected.QuicPersistentCongestionX86_64

namespace Quic.PersistentCongestion.Linked

open scoped Classical

open Quic.CCLost (Apart connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)

def X86Expected (p : Profile) : Prop :=
  ∀ (l : Load p) (s : X86.Cpu) (history : List Packet),
    X86_64.Entry l.actualEntry s →
    CallerImage l s.mem.read (X86_64.conn s) →
    s.mem.readSize .q s.regs.rsp = returnPC l →
    ExactSummary (X86_64.before s) history (s.mem.readSize .q (X86_64.spanPtr s)) →
    l.actualCall + callDisplacement p = l.actualEntry ∧
    ∃ t trace, X86_64.Fetched l.actualEntry s trace t ∧ X86_64.NormalReturn s t ∧
      t.rip = returnPC l ∧ trace.length ≤ 25 ∧
      t.mem = if (X86_64.before s).establishes history then
        ((s.mem.writeSize .q (X86_64.conn s + 0x8b8) 2400).writeSize .q
          (X86_64.conn s + 0x8c8) 0).writeSize .q (X86_64.conn s + 0x8d8) (X86_64.before s).latestRTT
      else s.mem

end Quic.PersistentCongestion.Linked

namespace Quic.PersistentCongestion

open Quic.CCLost (relativeAddress TraceEvent)

def X86_64.addresses (base : Word) (s : X86.Cpu) : Addresses := ⟨base, conn s, spanPtr s, s.regs.rsp⟩

def X86_64.observations (base : Word) (s : X86.Cpu) : List TraceEvent :=
  trace .x86 (addresses base s) (controls (before s) (s.mem.readSize .q (spanPtr s)))

def X86_64.ObservedExecution : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched base s (observations base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (observations base s).length ≤ 25

end Quic.PersistentCongestion

namespace Quic.PersistentCongestion.Baseline

open Quic.CCLost (AlignedExtent Apart TraceEvent connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)
open Quic.Baseline (Region)

def X86Frame : Prop :=
  ∀ base (s t : X86.Cpu), X86_64.Entry base s → t.mem = X86_64.referenceMemory s →
    ∀ addr, untouched (X86_64.conn s) addr → t.mem.read addr = s.mem.read addr

def X86Determinism : Prop :=
  ∀ base s a b t u, X86_64.Fetched base s a t → X86_64.Fetched base s b u →
    a.length = b.length → a = b ∧ t = u

def X86Capacity : Prop :=
  ∀ base s, X86_64.Entry base s → validExtents .x86 (X86_64.addresses base s) ∧
    Partition .x86 (X86_64.addresses base s)

def X86Result : Prop :=
  ∀ base s t, X86_64.Entry base s → X86_64.Fetched base s (X86_64.observations base s) t →
    t.mem = X86_64.referenceMemory s ∧ X86_64.NormalReturn s t

def X86Rollback : Prop :=
  ∀ base s t, X86_64.Entry base s → X86_64.Fetched base s (X86_64.observations base s) t →
    ¬ (X86_64.before s).duration < (s.mem.readSize .q (X86_64.spanPtr s)).toNat → t.mem = s.mem

/-- The images have no outgoing transfer instruction apart from return.
This is a static obligation on all reachable modeled instruction rows. -/
def X86Effects : Prop :=
  ∀ off ∈ sites .x86 ⟨true,false,true,true,true,true,true⟩, ∃ instr,
    X86_64.decode (X86_64.bytes.drop off) = some instr ∧
    match instr.op with
    | .mov .. | .shift .. | .bin .. | .jcc .. | .ret => True
    | _ => False

def x86Claims (p : Profile) : CoreClaims :=
  ⟨X86_64.bytes, X86Result, X86Capacity, X86Rollback, X86Frame, X86_64.ObservedExecution,
    X86Determinism, X86Effects, Linked.X86Expected p⟩

def LinuxX86Expected : Prop := Quic.Baseline.Equal (requirements (x86Claims .linuxX86))
def WindowsX86Expected : Prop := Quic.Baseline.Equal (requirements (x86Claims .windowsX86))
def MacosX86Expected : Prop := Quic.Baseline.Equal (requirements (x86Claims .macosX86))

end Quic.PersistentCongestion.Baseline
