import Expected.QuicDetectLossBatch
import Expected.QuicPersistentCongestionRISCV64Baseline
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

def pcCode (l : Load .linuxRV) : Region := ⟨l.actualEntry,132⟩

open Quic.RISCV64.WordRAM

def pcConn (a : Invocation) := (buffers a).state +
  RangesAdd.readWord (mappedBytesView a.physical a.initial) (buffers a).request.toNat
def pcSpan (a : Invocation) := (buffers a).frameBase .linuxRV + 176

/-- Only the four input state words, the span and the installed code are
    in the stable read footprint of this call. -/
def pcScope (a : Invocation) (l : Load .linuxRV) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .Load .Data ∧ n = 8 ∧ PersistentCongestion.RISCV64.ReadField (pcConn a) (pcSpan a) v) ∨
  (access = .InstructionFetch () ∧ inside (pcCode l) v n)

structure PCEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) where
  installed : Installed .linuxRV (buffers a) (pcCode (d.load .persistent))
  footprint : Nat → Prop
  ordinary : ∀ s, CallFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (pcScope a (d.load .persistent))
  words : ∀ s, CallFrame a s → StableWordRAM s footprint
  reserve : ∀ off, PersistentCongestion.RISCV64.WriteField off → ∀ i < 8,
    ¬ footprint (a.physical (pcConn a + off + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, CallFrame a s → ∀ i ∈ PersistentCongestion.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (CCLost.relativeAddress (d.load .persistent).actualEntry i)
      (PersistentCongestion.RISCV64.halfword i) (PersistentCongestion.RISCV64.halfword (i+2))

/-- Raw fetched steps stop at the actual continuation. No status, frame,
    memory postcondition or prescribed path is assumed. -/
def pcOne (l : Load .linuxRV) (s t : RAMMachine) : Prop :=
  s.regs.get? .PC ≠ some (continuation l) ∧
  (retireFetched PersistentCongestion.RISCV64.executeSite).run s = .ok true t

def pcRaw (l : Load .linuxRV) (s t : RAMMachine) :=
  StreamAcked.Registered.Path (pcOne l) s t ∧ t.regs.get? .PC = some (continuation l)

def PCRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) (es : List CCLost.TraceEvent)
    (t : RAMMachine) : Prop :=
  ∃ c : PersistentCongestion.RISCV64.Entry, c.initial = s ∧ c.base = l.actualEntry ∧
    c.conn = pcConn a ∧ c.span = pcSpan a ∧ c.map = mapping a s ∧
    c.physical = (fun off => a.physical (pcConn a + off)) ∧
    PersistentCongestion.Linked.CallerImage l (fun v => (mappedBytes c.map v 1).truncate 8) c.conn ∧
    c.target = PersistentCongestion.Linked.returnPC l ∧
    PersistentCongestion.Linked.ExactSummary (PersistentCongestion.RISCV64.before c)
      (batch a.input.x.history (scanResult a.input.x).lost) (PersistentCongestion.RISCV64.spanValue c) ∧
    es = PersistentCongestion.RISCV64.observations c ∧
    PersistentCongestion.RISCV64.Fetched l.actualEntry s es t ∧ pcRaw l s t

end Quic.DetectLoss.Machine.RISCV64
