import Expected.QuicOnOpenStreamRISCV64Engine
import Expected.QuicOnOpenStreamMachine
import Expected.QuicStreamNewRISCV64Complete
import Expected.QuicLookupRISCV64
import Expected.QuicActionRISCV64
import Expected.QuicAssignIDsRISCV64Baseline

noncomputable section
namespace Quic.OnOpenStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

structure Invocation where
  initial : RAMMachine
  caller : Load .linuxRV
  calls : Calls .linuxRV
  b : Buffers
  x : Input
  physical : Address → Address
  footprint : Nat → Prop


/-- The append borrows its newly prepared request and the immutable list
    size. Protect them only for this nested invocation. -/
def appendFootprint (a : Invocation) (i : Nat) : Prop :=
  a.footprint i ∨ ∃ v, i = (a.physical v).toNat ∧
    ((Region.mk (a.b.appendArg .linuxRV) 16).Contains v ∨
     (Region.mk a.b.actions 8).Contains v)

def actionInput (a : Invocation) (s : RAMMachine) : Quic.Action.RISCV64.Guest :=
  ⟨s, a.physical, fun _ => True, fun _ => True, appendFootprint a, a.b.capacity⟩

def throughLookup (b : Lookup.Buffers) (s t : RAMMachine) : Prop :=
  Quic.SetLossTimer.RFC9002.First (Quic.Lookup.RVBody.advance .connection b) (fun u => u.regs.get? .PC = some b.ret) s t

def throughIDs (a : Invocation) (s t : RAMMachine) (es : List AssignIDs.Access) : Prop :=
  Quic.AssignIDs.RISCV64.Executes es s t ∧ t.regs.get? .PC = some (continuation a.calls.assign) ∧
    ∀ e ∈ es, e.pc ≠ continuation a.calls.assign

def throughAction (a : Invocation) (s t : RAMMachine) (es : List Action.Registered.InstructionEvent) : Prop :=
  Quic.Action.RISCV64.Executes (continuation a.calls.action) es s t

def transition (a : Invocation) (k : Callee) (s t : RAMMachine) : Prop :=
  match k with
  | .conn => throughLookup (a.b.connBuffers .linuxRV) s t
  | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine
      .linuxRV (a.b.newBuffers .linuxRV) s es t
  | .assign => ∃ es, throughIDs a s t es
  | .action => ∃ es, throughAction a s t es

def lookupWitness (a : Invocation) (s t : RAMMachine) (es : List Slot.Registered.Obs) : Prop :=
  ∃ d : Quic.Lookup.RVBody.Call .connection,
    d.g.s = s ∧ d.g.d.b = a.b.connBuffers .linuxRV ∧
    d.g.d.l = a.calls.conn ∧ d.g.d.ch = a.calls.slot ∧
    Slot.Registered.Agrees (lookupValues a.x) d.g.d.v ∧
    d.g.physical = a.physical ∧ Lookup.Witness (Quic.Lookup.RVBody.model .connection) d t es

def creationWitness (a : Invocation) (s t : RAMMachine) (es : List Event) : Prop :=
  ∃ d : Quic.StreamNew.RISCV64.Invocation,
    d.initial = s ∧ d.calls = a.calls.nested ∧
    Quic.StreamNew.RISCV64.buffers d = a.b.newBuffers .linuxRV ∧
    d.physical = a.physical ∧ Quic.StreamNew.RISCV64.Loaded a.calls.create d ∧
    StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine .linuxRV (Quic.StreamNew.RISCV64.buffers d) s es t

def assignmentWitness (a : Invocation) (s t : RAMMachine) (es : List AssignIDs.Access) : Prop :=
  ∃ d : Quic.AssignIDs.RISCV64.Guest, d.machine = s ∧
    d.physicalAt = a.physical ∧ Quic.AssignIDs.RISCV64.Loaded a.calls.assign d ∧ throughIDs a s t es

def actionWitness (a : Invocation) (s t : RAMMachine) (es : List Action.Registered.InstructionEvent) : Prop :=
  Quic.Action.RISCV64.Entry a.calls.action (actionInput a s) ∧ throughAction a s t es

def coverage : Prop :=
  Equal (Lookup.requirements (Quic.Lookup.RVBody.model .connection)) ∧
  Equal (StreamNew.Registered.requirements (Quic.StreamNew.RISCV64.machine).model) ∧
  Equal (AssignIDs.requirements (Quic.AssignIDs.RISCV64.registered)) ∧
  Equal (Quic.Action.RISCV64.registered).Requirements

def children (a : Invocation) : Children RAMMachine where
  run := transition a
  witness k s t e := coverage ∧ match k, e with
    | .conn, .conn es => lookupWitness a s t es
    | .create, .create es => creationWitness a s t es
    | .assign, .assign es => assignmentWitness a s t es
    | .action, .action es => actionWitness a s t es
    | _, _ => False

end Quic.OnOpenStream.RISCV64
