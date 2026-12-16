import Expected.QuicRefAckedRISCV64FindEnv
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


def lookupState (c : RefStream.RISCV64.Context) (s : RAMMachine) : RefStream.RISCV64.State := ⟨c,s⟩

def lookupCall (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) : RefStream.RISCV64.CallState :=
  let p := buffers a
  ⟨s,l.actualEntry,p.state,p.extent,p.request,p.arg .linuxRV,
    a.physical (p.arg .linuxRV),continuation l⟩

def FindRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) (es : List RefStream.Registered.TraceEvent)
    (t : RAMMachine) : Prop :=
  ∃ c : RefStream.RISCV64.Context, c.p = lookupCall a l s ∧
    c.mapping = mapping a s ∧ RefStream.RISCV64.Entry l (lookupState c s) ∧
    RefStream.RISCV64.registered.fetched l (lookupState c s) es (lookupState c t)

end Quic.RefAcked.RISCV64
