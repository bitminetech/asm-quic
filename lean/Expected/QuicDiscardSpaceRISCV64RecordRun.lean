import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceRV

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

abbrev RecordEvent := Quic.Vget.TraceEvent

def recordRaw {l : Load .linuxRV} (a : Invocation) (d : Children l) (s t : RAMMachine) : Prop :=
  SetLossTimer.RFC9002.First (DropSpaceRecords.RISCV64.advance (recordGuest a d s)) (DropSpaceRecords.RISCV64.stop (recordGuest a d s)) s t

def RecordRun {l : Load .linuxRV} (a : Invocation) (d : Children l) (s : RAMMachine) (es : List RecordEvent) (t : RAMMachine) : Prop :=
  recordRaw a d s t ∧
    DropSpaceRecords.RISCV64.Route (recordGuest a d s) s es t

end Quic.DiscardSpace.Machine.RISCV64
