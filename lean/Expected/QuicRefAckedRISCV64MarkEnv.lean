import Expected.QuicRefAckedRISCV64Entry
import Expected.QuicRefAckedSites
import Expected.QuicStreamResetAckedRVBaseline

noncomputable section

namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

def markCode (l : Load .linuxRV) : Region := ⟨l.actualEntry,16⟩

structure MarkEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) : Prop where
  valid : (markCode (d.load .reset)).Valid
  state : (buffers a).ram.Disjoint (markCode (d.load .reset))
  stack : ((buffers a).stackRead .linuxRV).Disjoint (markCode (d.load .reset))
  separate : ((buffers a).code .linuxRV).Disjoint (markCode (d.load .reset))
  physical : ∀ v, canWrite (buffers a) v 8 → (Region.mk (a.physical v) 8).Valid
  fetch : ∀ s, CallFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ i ∈ StreamResetAcked.RISCV64.offsets,
    InitialFetchGranules (mapping a s) t ((d.load .reset).actualEntry + BitVec.ofNat 64 i)
      (StreamResetAcked.RISCV64.imageHalf i)
      (StreamResetAcked.RISCV64.highHalf (mapping a s) (d.load .reset).actualEntry i)

def markCall (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) :
    StreamResetAcked.RISCV64.CallState :=
  let flags := reg s .x10
  ⟨s,l.actualEntry,flags,mappedBytes (mapping a s) flags 8,a.physical flags,continuation l⟩

def markState (c : StreamResetAcked.RISCV64.Context) (s : RAMMachine) :
    StreamResetAcked.RISCV64.State := ⟨c,s⟩

def MarkRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine)
    (es : List StreamResetAcked.Registered.TraceEvent) (t : RAMMachine) : Prop :=
  ∃ c : StreamResetAcked.RISCV64.Context, c.p = markCall a l s ∧
    c.mapping = mapping a s ∧ StreamResetAcked.RISCV64.LoadedEntry l (markState c s) ∧
    StreamResetAcked.RISCV64.registered.fetched l (markState c s) es (markState c t)

def markRaw (s t : RAMMachine) := (StreamResetAcked.RISCV64.retireSteps 5).run s = .ok true t

end Quic.RefAcked.RISCV64
