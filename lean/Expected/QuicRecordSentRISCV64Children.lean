import Expected.QuicRecordSentRISCV64Engine
import Expected.QuicRecordSentEntry
import Expected.QuicRecordAtRVBaseline
import Expected.QuicSpaceRV
import Expected.QuicCopyRISCV64Baseline
import Expected.QuicSetLossTimerRFCRISCV64Baseline


noncomputable section
namespace Quic.RecordSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  calls : Calls .linuxRV
  b : Buffers
  x : Input
  physical : Address → Address
  footprint : Nat → Prop


def throughCopy (a : Invocation) (s t : RAMMachine) (es : List Quic.Copy.RISCV64.Event) : Prop :=
  Quic.Copy.RISCV64.ObservedReplay s es t ∧
  (∀ e ∈ es, e.pc ≠ continuation a.calls.copy) ∧
  t.regs.get? .PC = some (continuation a.calls.copy)

def transition (a : Invocation) (k : Callee) (s t : RAMMachine) : Prop :=
  match k with
  | .record => (Quic.RecordAt.RISCV64.retireSteps 15).run s = .ok true t
  | .space => (Quic.Space.RISCV64.retireSteps 7).run s = .ok true t
  | .copy => ∃ es, throughCopy a s t es
  | .timer => Quic.SetLossTimer.RFC9002.First ((Quic.SetLossTimer.RFC9002.RISCV64.registered .linux).advance a.b.timer)
      (fun u => (Quic.SetLossTimer.RFC9002.RISCV64.registered .linux).pc u = some (a.b.timerRet .linuxRV)) s t

def recordWitness (a : Invocation) (s t : RAMMachine) (es : List RecordAt.Registered.TraceEvent) : Prop :=
  ∃ ctx : Quic.RecordAt.RISCV64.Context,
    (Quic.RecordAt.RISCV64.registered).admitted a.calls.record ⟨ctx,s⟩ ∧
    (Quic.RecordAt.RISCV64.registered).fetched a.calls.record ⟨ctx,s⟩ es ⟨ctx,t⟩ ∧
    (∀ v, ctx.mapping.byteAt v = mappedRead a.physical s v)

def spaceWitness (a : Invocation) (s t : RAMMachine) (es : List Space.Registered.TraceEvent) : Prop :=
  ∃ ctx : Quic.Space.RISCV64.Context,
    (Quic.Space.RISCV64.registered).admitted a.calls.space ⟨ctx,s⟩ ∧
    (Quic.Space.RISCV64.registered).fetched a.calls.space ⟨ctx,s⟩ es ⟨ctx,t⟩ ∧
    (∀ v, ctx.mapping.byteAt v = mappedRead a.physical s v)

def timerWitness (a : Invocation) (s t : RAMMachine) (es : List (PTOPeriod.Event)) : Prop :=
  ∃ d : Quic.SetLossTimer.RFC9002.RISCV64.Invocation .linux,
    d.load = a.calls.timer ∧ d.cpu = s ∧ d.physical = a.physical ∧ (Quic.SetLossTimer.RFC9002.RISCV64.registered .linux).inputs d = a.x.timer ∧
    (Quic.SetLossTimer.RFC9002.RISCV64.registered .linux).admitted d ∧ Quic.SetLossTimer.RFC9002.Registered.Witness (Quic.SetLossTimer.RFC9002.RISCV64.registered .linux) d t es

def copyWitness (a : Invocation) (s t : RAMMachine) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy a s t raw ∧ es = raw.map Quic.Copy.RISCV64.registeredAccess ∧
    ∃ d : Quic.Copy.RISCV64.Input, d.call.state = s ∧ d.physicalAt = a.physical ∧
      Quic.Copy.RISCV64.Loaded a.calls.copy d ∧
      Quic.Copy.RISCV64.registered.run a.calls.copy d es ⟨t, a.physical⟩

def coverage : Prop :=
  Equal (Quic.RecordAt.RISCV64.registered).Requirements ∧
  Equal (Quic.Space.RISCV64.registered).Requirements ∧
  Equal (Copy.Registered.requirements (Quic.Copy.RISCV64.registered)) ∧
  Equal (Quic.SetLossTimer.RFC9002.Registered.requirements (Quic.SetLossTimer.RFC9002.RISCV64.registered .linux))

def children (a : Invocation) : Children RAMMachine where
  run := transition a
  witness k s t e := coverage ∧ match k, e with
    | .record, .record es => recordWitness a s t es
    | .space, .space es => spaceWitness a s t es
    | .copy, .copy es => copyWitness a s t es
    | .timer, .timer es => timerWitness a s t es
    | _, _ => False

end Quic.RecordSent.RISCV64
