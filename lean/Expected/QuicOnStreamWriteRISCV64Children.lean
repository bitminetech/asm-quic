import Expected.QuicOnStreamWriteRISCV64Engine
import Expected.QuicOnStreamWriteEntry
import Expected.QuicStreamResetLocalRISCV64Complete
import Expected.QuicLookupRISCV64
import Expected.QuicHeapAllocRISCV64
import Expected.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.OnStreamWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  calls : Calls .linuxRV
  b : Buffers
  x : Input
  physical : Address → Address
  footprint : Nat → Prop


def throughLookup (b : Lookup.Buffers) (s t : RAMMachine) : Prop :=
  Quic.SetLossTimer.RFC9002.First (Quic.Lookup.RVBody.advance .stream b) (fun u => u.regs.get? .PC = some b.ret) s t

def throughAlloc (a : Invocation) (s t : RAMMachine) (es : List HeapAlloc.Registered.Event) : Prop :=
  Quic.HeapAlloc.RISCV64.Steps a.b.alloc es s t ∧
  t.regs.get? .PC = some (continuation a.calls.alloc)

def throughReset (a : Invocation) (s t : RAMMachine) (es : List Event) : Prop :=
  let b := a.b.resetBuffers .linuxRV
  Quic.StreamResetLocal.RISCV64.FullSteps b.entry b.dropEntry (b.receiver .linuxRV).entry b.heapEntry es s t ∧
  t.regs.get? .PC = some (b.ret)

def throughCopy (a : Invocation) (s t : RAMMachine) (es : List Quic.Copy.RISCV64.Event) : Prop :=
  Quic.Copy.RISCV64.ObservedReplay s es t ∧
  (∀ e ∈ es, e.pc ≠ continuation a.calls.copy) ∧
  t.regs.get? .PC = some (continuation a.calls.copy)

def transition (a : Invocation) (k : Callee) (s t : RAMMachine) : Prop :=
  match k with
  | .lookup => throughLookup (a.b.lookupBuffers .linuxRV) s t
  | .alloc => ∃ es, throughAlloc a s t es
  | .copy => ∃ es, throughCopy a s t es
  | .reset => ∃ es, throughReset a s t es

def lookupWitness (a : Invocation) (s t : RAMMachine) (es : List Slot.Registered.Obs) : Prop :=
  ∃ d : Quic.Lookup.RVBody.Call .stream,
    d.g.s = s ∧ d.g.d.b = a.b.lookupBuffers .linuxRV ∧
    d.g.d.l = a.calls.lookup ∧ d.g.d.ch = a.calls.slot ∧
    Slot.Registered.Agrees (lookupValues a.x) d.g.d.v ∧
    d.g.physical = a.physical ∧ Lookup.Witness (Quic.Lookup.RVBody.model .stream) d t es

def allocationWitness (a : Invocation) (s t : RAMMachine) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.RISCV64.Invocation,
    d.initial = s ∧ d.physical = a.physical ∧
    Quic.HeapAlloc.RISCV64.buffers a.b.alloc d = a.b.allocBuffers .linuxRV ∧
    Quic.HeapAlloc.RISCV64.LoadedEntry a.calls.alloc d ∧ throughAlloc a s t es

def resetWitness (a : Invocation) (s t : RAMMachine) (es : List Event) : Prop :=
  ∃ d : Quic.StreamResetLocal.RISCV64.Invocation,
    d.initial = s ∧ d.callee = a.calls.drop ∧ d.heapLoad = a.calls.release ∧
    d.args = a.b.resetBuffers .linuxRV ∧ d.physical = a.physical ∧
    Quic.StreamResetLocal.RISCV64.Ready a.calls.reset d ∧
    Quic.StreamResetLocal.RISCV64.run a.calls.reset d es (d, t) ∧
    Quic.StreamResetLocal.RISCV64.allCalls a.calls.reset d es t

def copyWitness (a : Invocation) (s t : RAMMachine) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy a s t raw ∧ es = raw.map Quic.Copy.RISCV64.registeredAccess ∧
    ∃ d : Quic.Copy.RISCV64.Input, d.call.state = s ∧ d.physicalAt = a.physical ∧
      Quic.Copy.RISCV64.Loaded a.calls.copy d ∧
      Quic.Copy.RISCV64.registered.run a.calls.copy d es ⟨t, a.physical⟩

def coverage : Prop :=
  Equal (Lookup.requirements (Quic.Lookup.RVBody.model .stream)) ∧
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.RISCV64.registered)) ∧
  Equal (Copy.Registered.requirements (Quic.Copy.RISCV64.registered)) ∧
  Equal (StreamResetLocal.Registered.requirements (Quic.StreamResetLocal.RISCV64.registered))

def children (a : Invocation) : Children RAMMachine where
  run := transition a
  witness k s t e := coverage ∧ match k, e with
    | .lookup, .lookup es => lookupWitness a s t es
    | .alloc, .alloc es => allocationWitness a s t es
    | .copy, .copy es => copyWitness a s t es
    | .reset, .reset es => resetWitness a s t es
    | _, _ => False
end Quic.OnStreamWrite.RISCV64
