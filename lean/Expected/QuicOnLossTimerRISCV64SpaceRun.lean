import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicSpaceRV
noncomputable section

namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered


def pnState (c : Space.RISCV64.Context) (s : RAMMachine) : Space.RISCV64.State := ⟨c,s⟩

def SpaceRun (a : Invocation) (l : Load .linuxRV) (s : RAMMachine)
    (es : List Space.Registered.TraceEvent) (t : RAMMachine) : Prop :=
  ∃ c : Space.RISCV64.Context, c.mapping = mapping a s ∧
    c.p.physical = a.physical c.p.output ∧ Space.RISCV64.Entry l (pnState c s) ∧
    Space.RISCV64.registered.fetched l (pnState c s) es (pnState c t)

def spaceRaw (s t : RAMMachine) : Prop :=
  (Space.RISCV64.retireSteps 7).run s = .ok true t

end Quic.OnLossTimer.RISCV64
