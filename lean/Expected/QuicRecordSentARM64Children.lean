import Expected.QuicRecordSentARM64Engine
import Expected.QuicRecordSentEntry
import Expected.QuicRecordAtARM64Baseline
import Expected.QuicSpaceARM64
import Expected.QuicCopyARM64Baseline
import Expected.QuicSetLossTimerRFCARM64Baseline


namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

abbrev OS := Quic.RecordAt.ARM64.OS

def spaceOS : OS → Quic.Space.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def spaceLoad (os : OS) (l : Load os.profile) : Load (spaceOS os).profile :=
  (show os.profile = (spaceOS os).profile by cases os <;> rfl) ▸ l

def copyOS : OS → Quic.Copy.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def copyLoad (os : OS) (l : Load os.profile) : Load (copyOS os).profile :=
  (show os.profile = (copyOS os).profile by cases os <;> rfl) ▸ l

def timerOS : OS → Quic.SetLossTimer.RFC9002.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def timerLoad (os : OS) (l : Quic.SetLossTimer.RFC9002.Registered.Load (timerProfile os.profile)) :
    Quic.SetLossTimer.RFC9002.Registered.Load (timerOS os).profile :=
  (show timerProfile os.profile = (timerOS os).profile by cases os <;> rfl) ▸ l

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers
  x : Input

variable {os : OS}

def throughCopy (a : Invocation os) (s t : State) (es : List Quic.Copy.ARM64.Event) : Prop :=
  Quic.Copy.ARM64.Executes a.b.copy es s t ∧
  (∀ e ∈ es, e.1 ≠ continuation a.calls.copy) ∧
  t.pc = continuation a.calls.copy

def transition (a : Invocation os) (k : Callee) (s t : State) : Prop :=
  match k with
  | .record => ∃ es, (Quic.RecordAt.ARM64.registered os).fetched a.calls.record s es t
  | .space => ∃ es, (Quic.Space.ARM64.registered (spaceOS os)).fetched (spaceLoad os a.calls.space) s es t
  | .copy => ∃ es, throughCopy a s t es
  | .timer => Quic.SetLossTimer.RFC9002.First ((Quic.SetLossTimer.RFC9002.ARM64.registered (timerOS os)).advance a.b.timer)
      (fun u => (Quic.SetLossTimer.RFC9002.ARM64.registered (timerOS os)).pc u = some (a.b.timerRet os.profile)) s t

def recordWitness (a : Invocation os) (s t : State) (es : List RecordAt.Registered.TraceEvent) : Prop :=
  (Quic.RecordAt.ARM64.registered os).admitted a.calls.record s ∧
    (Quic.RecordAt.ARM64.registered os).fetched a.calls.record s es t

def spaceWitness (a : Invocation os) (s t : State) (es : List Space.Registered.TraceEvent) : Prop :=
  (Quic.Space.ARM64.registered (spaceOS os)).admitted (spaceLoad os a.calls.space) s ∧
    (Quic.Space.ARM64.registered (spaceOS os)).fetched (spaceLoad os a.calls.space) s es t

def timerWitness (a : Invocation os) (s t : State) (es : List (Address × List (Address × Nat) × List (Address × Nat))) : Prop :=
  ∃ d : Quic.SetLossTimer.RFC9002.ARM64.Invocation (timerOS os),
    d.load = (timerLoad os a.calls.timer) ∧ d.cpu = s ∧ (Quic.SetLossTimer.RFC9002.ARM64.registered (timerOS os)).inputs d = a.x.timer ∧
    (Quic.SetLossTimer.RFC9002.ARM64.registered (timerOS os)).admitted d ∧ Quic.SetLossTimer.RFC9002.Registered.Witness (Quic.SetLossTimer.RFC9002.ARM64.registered (timerOS os)) d t es

def copyWitness (a : Invocation os) (s t : State) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy a s t raw ∧ es = raw.map Quic.Copy.ARM64.registeredAccess ∧
    Quic.Copy.ARM64.Loaded (copyOS os) (copyLoad os a.calls.copy) s ∧
    (Quic.Copy.ARM64.registered (copyOS os)).run (copyLoad os a.calls.copy) s es t

def coverage (os : OS) : Prop :=
  Equal (Quic.RecordAt.ARM64.registered os).Requirements ∧
  Equal (Quic.Space.ARM64.registered (spaceOS os)).Requirements ∧
  Equal (Copy.Registered.requirements (Quic.Copy.ARM64.registered (copyOS os))) ∧
  Equal (Quic.SetLossTimer.RFC9002.Registered.requirements (Quic.SetLossTimer.RFC9002.ARM64.registered (timerOS os)))

def children (a : Invocation os) : Children State where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .record, .record es => recordWitness a s t es
    | .space, .space es => spaceWitness a s t es
    | .copy, .copy es => copyWitness a s t es
    | .timer, .timerPairs es => timerWitness a s t es
    | _, _ => False

end Quic.RecordSent.ARM64
