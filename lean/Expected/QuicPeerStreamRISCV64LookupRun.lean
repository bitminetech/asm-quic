import Expected.QuicPeerStreamRISCV64Platform

noncomputable section
namespace Quic.PeerStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

def lookupRun (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ events, StreamFind.RISCV64.Complete a.b.lookup (a.b.lookupRet .linuxRV) s events t

def lookupCoverage := StreamFind.RISCV64.LinuxExpected

def lookupWitness (a : Invocation) (s t : RAMMachine) (es : StreamFind.Registered.Trace) : Prop :=
  ∃ u v : StreamFind.RISCV64.Invocation,
    u.cpu = s ∧ v.cpu = t ∧ StreamFind.RISCV64.registered.admitted a.calls.lookup u ∧
    StreamFind.RISCV64.registered.completed a.calls.lookup u es v

end Quic.PeerStream.RISCV64
