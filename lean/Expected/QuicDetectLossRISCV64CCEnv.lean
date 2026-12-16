import Expected.QuicCCLostRISCV64Baseline
import Expected.QuicStreamAckedRaw
import Expected.QuicDetectLossRISCV64Invocation
import Expected.QuicDetectLossSites
import Expected.QuicDetectLossKids

noncomputable section

namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

def ccCode (l : Load .linuxRV) : Region := ⟨l.actualEntry,52⟩

structure CCEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) : Prop where
  installed : Installed .linuxRV (buffers a) (ccCode (d.load .congestion))
  fetch : ∀ s, CallFrame a s → ∀ u, ResidentFrame a.footprint s u → ∀ i ∈ CCLost.RISCV64.offsets,
    let base := (d.load .congestion).actualEntry
    InitialFetchGranules (mapping a s) u (CCLost.relativeAddress base i)
      (CCLost.RISCV64.halfword i) (CCLost.RISCV64.highHalf (mapping a s) base i)
  padding : ∀ s, CallFrame a s → ∀ i (hi : i < CCLost.Registered.terminalPadding.length),
    mappedBytes (mapping a s) (CCLost.relativeAddress (d.load .congestion).actualEntry
      (CCLost.RISCV64.bytes.length + i)) 1 = BitVec.ofNat 64 CCLost.Registered.terminalPadding[i].toNat

/-- Raw fetched steps stop at the actual continuation. No status, frame,
    memory postcondition or prescribed path is assumed. -/
def ccOne (l : Load .linuxRV) (s t : RAMMachine) : Prop :=
  s.regs.get? .PC ≠ some (continuation l) ∧
  (retireFetched CCLost.RISCV64.executeSite).run s = .ok true t

def ccRaw (l : Load .linuxRV) (s t : RAMMachine) :=
  StreamAcked.Registered.Path (ccOne l) s t ∧ t.regs.get? .PC = some (continuation l)

def ccCall (_a : Invocation) (l : Load .linuxRV) (s : RAMMachine) : CCLost.RISCV64.Call :=
  ⟨s,l.actualEntry,reg s .x10,reg s .x11,reg s .x12,reg s .x2,continuation l⟩

def CCRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) (es : List CCLost.TraceEvent)
    (t : RAMMachine) : Prop :=
  ∃ c : CCLost.RISCV64.Context, c.p = ccCall a l s ∧ c.map = mapping a s ∧
    c.physical = (fun off => a.physical (reg s .x10 + off)) ∧
    CCLost.RISCV64.LoadedEntry l c ∧ es = CCLost.RISCV64.expectedTrace c ∧
    CCLost.RISCV64.Fetched l.actualEntry s es t ∧ ccRaw l s t

end Quic.DetectLoss.Machine.RISCV64
