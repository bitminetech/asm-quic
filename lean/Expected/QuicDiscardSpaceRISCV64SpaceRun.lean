import Reference.QuicRangesAdd
import Expected.QuicDiscardSpaceRISCV64SpaceEnv
noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered


def pnState (c : Space.RISCV64.Context) (s : RAMMachine) : Space.RISCV64.State := ⟨c,s⟩

def pnCall (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) : Space.RISCV64.CallState :=
  let p := buffers a
  ⟨s,l.actualEntry,(p.request + 8),p.arg .linuxRV,
    a.physical (p.arg .linuxRV),Quic.RangesAdd.readWord (mappedBytesView a.physical a.initial) (p.request.toNat + 8),continuation l⟩

def SpaceRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine) (es : List Space.Registered.TraceEvent)
    (t : RAMMachine) : Prop :=
  ∃ c : Space.RISCV64.Context, c.p = pnCall a l s ∧
    c.mapping = mapping a s ∧ Space.RISCV64.Entry l (pnState c s) ∧
    Space.RISCV64.registered.fetched l (pnState c s) es (pnState c t)

end Quic.DiscardSpace.Machine.RISCV64
