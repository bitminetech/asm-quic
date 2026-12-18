import Expected.QuicSegmentAddRISCV64Engine
import Expected.QuicSegmentAddEntry
import Expected.QuicHeapAllocRISCV64

noncomputable section
namespace Quic.SegmentAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.SegmentAdd.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  calls : Calls .linuxRV
  b : Buffers
  x : Input
  physical : Address → Address
  footprint : Nat → Prop


def throughAlloc (a : Invocation) (s t : RAMMachine) (es : List HeapAlloc.Registered.Event) : Prop :=
  Quic.HeapAlloc.RISCV64.Steps a.b.alloc es s t ∧
  t.regs.get? .PC = some (continuation a.calls.alloc)

def transition (a : Invocation) (k : Callee) (s t : RAMMachine) : Prop :=
  match k with
  | .alloc => ∃ es, throughAlloc a s t es

def allocationWitness (a : Invocation) (s t : RAMMachine) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.RISCV64.Invocation,
    d.initial = s ∧ d.physical = a.physical ∧
    Quic.HeapAlloc.RISCV64.buffers a.b.alloc d = a.b.allocBuffers .linuxRV ∧
    Quic.HeapAlloc.RISCV64.LoadedEntry a.calls.alloc d ∧ throughAlloc a s t es

def coverage : Prop :=
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.RISCV64.registered))

def children (a : Invocation) : Children RAMMachine where
  run := transition a
  witness k s t e := coverage ∧ match k, e with
    | .alloc, .alloc es => allocationWitness a s t es
    | _, _ => False
end Quic.SegmentAdd.RISCV64
