import Expected.QuicOnOpenStreamARM64Engine
import Expected.QuicOnOpenStreamMachine
import Expected.QuicStreamNewARM64Complete
import Expected.QuicLookupARM64
import Expected.QuicActionARM64
import Expected.QuicAssignIDsARM64Baseline

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

abbrev OS := Quic.StreamNew.ARM64.OS

def lookupOS : OS → Quic.Lookup.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def lookupLoad (os : OS) (l : Load os.profile) : Load (lookupOS os).profile :=
  (show os.profile = (lookupOS os).profile by cases os <;> rfl) ▸ l

def assignOS : OS → Quic.AssignIDs.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def assignLoad (os : OS) (l : Load os.profile) : Load (assignOS os).profile :=
  (show os.profile = (assignOS os).profile by cases os <;> rfl) ▸ l

def actionOS : OS → Quic.Action.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def actionLoad (os : OS) (l : Load os.profile) : Load (actionOS os).profile :=
  (show os.profile = (actionOS os).profile by cases os <;> rfl) ▸ l

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers
  x : Input

variable {os : OS}

def actionInput (a : Invocation os) (s : State) : Quic.Action.ARM64.Input :=
  ⟨s, a.b.capacity⟩

def throughLookup (b : Lookup.Buffers) (s t : State) : Prop :=
  Quic.SetLossTimer.RFC9002.First (Quic.Lookup.ARM64.advance) (fun u => u.pc = b.ret) s t

def throughIDs (a : Invocation os) (s t : State) (es : List AssignIDs.Access) : Prop :=
  Quic.AssignIDs.ARM64.Executes a.calls.assign.actualEntry (continuation a.calls.assign) es s t

def throughAction (a : Invocation os) (s t : State) (es : List Action.Registered.InstructionEvent) : Prop :=
  Quic.Action.ARM64.Executes a.calls.action.actualEntry (continuation a.calls.action) es s t

def transition (a : Invocation os) (k : Callee) (s t : State) : Prop :=
  match k with
  | .conn => throughLookup (a.b.connBuffers os.profile) s t
  | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.ARM64.engine
      os.profile (a.b.newBuffers os.profile) s es t
  | .assign => ∃ es, throughIDs a s t es
  | .action => ∃ es, throughAction a s t es

def lookupWitness (a : Invocation os) (s t : State) (es : List Slot.Registered.Obs) : Prop :=
  ∃ d : Quic.Lookup.ARM64.Call (lookupOS os) .connection,
    d.s = s ∧ d.d.b = a.b.connBuffers os.profile ∧
    d.d.l = (lookupLoad os a.calls.conn) ∧ d.d.ch = (lookupLoad os a.calls.slot) ∧
    Slot.Registered.Agrees (lookupValues a.x) d.d.v ∧
    Lookup.Witness (Quic.Lookup.ARM64.model (lookupOS os) .connection) d t es

def creationWitness (a : Invocation os) (s t : State) (es : List Event) : Prop :=
  ∃ d : Quic.StreamNew.ARM64.Invocation os,
    d.initial = s ∧ d.calls = a.calls.nested ∧
    Quic.StreamNew.ARM64.buffers d = a.b.newBuffers os.profile ∧
    Quic.StreamNew.ARM64.Loaded a.calls.create d ∧
    StreamNew.Registered.Runs Quic.StreamNew.ARM64.engine os.profile (Quic.StreamNew.ARM64.buffers d) s es t

def assignmentWitness (a : Invocation os) (s t : State) (es : List AssignIDs.Access) : Prop :=
  ∃ d : Quic.AssignIDs.ARM64.Guest, d.machine = s ∧
    Quic.AssignIDs.ARM64.Loaded (assignOS os) (assignLoad os a.calls.assign) d ∧ throughIDs a s t es

def actionWitness (a : Invocation os) (s t : State) (es : List Action.Registered.InstructionEvent) : Prop :=
  Quic.Action.ARM64.Entry (actionOS os) (actionLoad os a.calls.action) (actionInput a s) ∧ throughAction a s t es

def coverage (os : OS) : Prop :=
  Equal (Lookup.requirements (Quic.Lookup.ARM64.model (lookupOS os) .connection)) ∧
  Equal (StreamNew.Registered.requirements (Quic.StreamNew.ARM64.machine os).model) ∧
  Equal (AssignIDs.requirements (Quic.AssignIDs.ARM64.registered (assignOS os))) ∧
  Equal (Quic.Action.ARM64.registered (actionOS os)).Requirements

def children (a : Invocation os) : Children State where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .conn, .conn es => lookupWitness a s t es
    | .create, .create es => creationWitness a s t es
    | .assign, .assign es => assignmentWitness a s t es
    | .action, .action es => actionWitness a s t es
    | _, _ => False

end Quic.OnOpenStream.ARM64
