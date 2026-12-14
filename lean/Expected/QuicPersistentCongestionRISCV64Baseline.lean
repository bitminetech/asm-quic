import Expected.QuicPersistentCongestionBaseline
import Expected.QuicPersistentCongestionRISCV64Execution

namespace Quic.PersistentCongestion.Linked

open scoped Classical

open Quic.CCLost (Apart connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)

open Quic.RISCV64.WordRAM Quic.RISCV64.LinuxRAM in
def LinuxRVExpected : Prop :=
  ∀ (l : Load .linuxRV) (e : RISCV64.Entry) (history : List Packet),
    e.base = l.actualEntry →
    CallerImage l (fun a => mappedBytes e.map a 1 |>.truncate 8) e.conn →
    e.target = returnPC l →
    ExactSummary (RISCV64.before e) history (RISCV64.spanValue e) →
    l.actualCall + callDisplacement .linuxRV = l.actualEntry ∧
    ∃ t trace, RISCV64.Fetched e.base e.initial trace t ∧ RISCV64.NormalReturn e t ∧
      t.regs.get? .PC = some (returnPC l) ∧ trace.length ≤ 39 ∧
      t.mem = if (RISCV64.before e).establishes history then
        (patchWord (patchWord (patchWord e.initial (e.physical 0x8b8) 2400)
          (e.physical 0x8c8) 0) (e.physical 0x8d8) (RISCV64.before e).latestRTT).mem
      else e.initial.mem

end Quic.PersistentCongestion.Linked

namespace Quic.PersistentCongestion

open Quic.CCLost (relativeAddress TraceEvent)

def RISCV64.addresses (e : RISCV64.Entry) : Addresses := ⟨e.base, e.conn, e.span, 0⟩

def RISCV64.observations (e : RISCV64.Entry) : List TraceEvent :=
  trace .rv (addresses e) (controls (before e) (spanValue e))

def RISCV64.ObservedExecution : Prop :=
  ∀ e : RISCV64.Entry,
    ∃ t, Fetched e.base e.initial (observations e) t ∧ t.mem = referenceMemory e ∧
      NormalReturn e t ∧ (observations e).length ≤ 39

end Quic.PersistentCongestion

namespace Quic.PersistentCongestion.Baseline

open Quic.CCLost (AlignedExtent Apart TraceEvent connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)
open Quic.Baseline (Region)

open Quic.RISCV64.LinuxRAM in
def RVFrame : Prop :=
  ∀ (e : RISCV64.Entry) (t : RAMMachine), t.mem = RISCV64.referenceMemory e →
    ∀ addr, (∀ off, RISCV64.WriteField off → ¬ byteOf (e.physical off) 8 addr) →
      t.mem[addr.toNat]? = e.initial.mem[addr.toNat]?

def RVDeterminism : Prop :=
  ∀ base s a b t u, RISCV64.Fetched base s a t → RISCV64.Fetched base s b u →
    a.length = b.length → a = b ∧ t = u

def RVCapacity : Prop :=
  ∀ e : RISCV64.Entry, validExtents .rv (RISCV64.addresses e) ∧ Partition .rv (RISCV64.addresses e)

def RVResult : Prop :=
  ∀ (e : RISCV64.Entry) t, RISCV64.Fetched e.base e.initial (RISCV64.observations e) t →
    t.mem = RISCV64.referenceMemory e ∧ RISCV64.NormalReturn e t

def RVRollback : Prop :=
  ∀ (e : RISCV64.Entry) t, RISCV64.Fetched e.base e.initial (RISCV64.observations e) t →
    ¬ (RISCV64.before e).duration < (RISCV64.spanValue e).toNat → t.mem = e.initial.mem

def RVEffects : Prop :=
  ∀ row ∈ RISCV64.instructions,
    match row.2.2 with
    | .C_LUI .. | .C_ADD .. | .C_SLLI .. | .C_MV .. | .C_LI .. | .C_JR ..
    | .ITYPE .. | .RTYPE .. | .SHIFTIOP .. | .LOAD .. | .STORE .. | .BTYPE .. => True
    | _ => False

def rvClaims : CoreClaims :=
  ⟨RISCV64.image, RVResult, RVCapacity, RVRollback, RVFrame, RISCV64.ObservedExecution,
    RVDeterminism, RVEffects, Linked.LinuxRVExpected⟩

def LinuxRVExpected : Prop := Quic.Baseline.Equal (requirements rvClaims)

end Quic.PersistentCongestion.Baseline
