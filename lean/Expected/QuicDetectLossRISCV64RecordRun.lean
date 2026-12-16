import Expected.QuicDetectLossRISCV64RecordEnv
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


def recordState (c : RecordAt.RISCV64.Context) (s : RAMMachine) : RecordAt.RISCV64.State := ⟨c,s⟩

def lookupCall (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) : RecordAt.RISCV64.CallState :=
  let p := buffers a
  let m := mapping a s
  let c := reg s .x10
  ⟨s,l.actualEntry,c,p.work .linuxRV,p.lookupOut .linuxRV,
    mappedBytes m (c+2192) 8,mappedBytes m (c+2208) 8,mappedBytes m (c+2200) 8,
    mappedBytes m (p.work .linuxRV) 8,a.physical (p.lookupOut .linuxRV),continuation l⟩

def RecordRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) (es : List RecordAt.Registered.TraceEvent)
    (t : RAMMachine) : Prop :=
  ∃ c : RecordAt.RISCV64.Context, c.p = lookupCall a l s ∧
    c.mapping = mapping a s ∧ c.stack = (buffers a).frameBase .linuxRV ∧ RecordAt.RISCV64.LoadedEntry l (recordState c s) ∧
    RecordAt.RISCV64.registered.fetched l (recordState c s) es (recordState c t)

end Quic.DetectLoss.Machine.RISCV64
