import Expected.QuicTlsAppendRISCV64Aligned
import Expected.QuicCryptoOutRISCV64Engine
import Expected.QuicCryptoOutEntry
import Expected.QuicHeapAllocRISCV64

noncomputable section
namespace Quic.CryptoOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CryptoOut.Registered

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

def descriptorFootprint (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, (Region.mk (a.b.descriptor .linuxRV) 16).Contains v ∧
    (a.physical v).toNat = i

def guest (a : Invocation) (s : RAMMachine) : Quic.TlsAppend.RISCV64.Guest :=
  ⟨s, ⟨mappedRead a.physical s, fun _ => True, fun _ => True⟩, a.physical, descriptorFootprint a, a.b.msgSize, []⟩

def throughAppend (a : Invocation) (s t : RAMMachine) (es : List Quic.TlsAppend.Access) : Prop :=
  ∃ u, Quic.TlsAppend.RISCV64.AlignedRun a.calls.append (guest a s) es u ∧ u.machine = t

def transition (a : Invocation) (k : Callee) (s t : RAMMachine) : Prop :=
  match k with
  | .alloc => ∃ es, throughAlloc a s t es
  | .append => ∃ es, throughAppend a s t es

def allocationWitness (a : Invocation) (s t : RAMMachine) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.RISCV64.Invocation,
    d.initial = s ∧ d.physical = a.physical ∧
    Quic.HeapAlloc.RISCV64.buffers a.b.alloc d = a.b.allocBuffers .linuxRV ∧
    Quic.HeapAlloc.RISCV64.LoadedEntry a.calls.alloc d ∧ throughAlloc a s t es

def appendWitness (a : Invocation) (s t : RAMMachine) (es : List Quic.TlsAppend.Access) : Prop :=
  Quic.TlsAppend.RISCV64.AlignedLoaded a.calls.append (guest a s) ∧ throughAppend a s t es

def coverage : Prop :=
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.RISCV64.registered)) ∧
  Equal (Quic.TlsAppend.requirements (Quic.TlsAppend.RISCV64.registered))

def children (a : Invocation) : Children RAMMachine where
  run := transition a
  witness k s t e := coverage ∧ match k, e with
    | .alloc, .alloc es => allocationWitness a s t es
    | .append, .transcript es => appendWitness a s t es
    | _, _ => False
end Quic.CryptoOut.RISCV64
