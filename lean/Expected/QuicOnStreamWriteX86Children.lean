import Expected.QuicOnStreamWriteX86Engine
import Expected.QuicOnStreamWriteEntry
import Expected.QuicStreamResetLocalX86Complete
import Expected.QuicLookupX86_64
import Expected.QuicHeapAllocX86
import Expected.QuicCopyX86Baseline

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

abbrev OS := Quic.StreamResetLocal.X86_64.OS

def lookupOS : OS → Quic.Lookup.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def lookupLoad (os : OS) (l : Load os.profile) : Load (lookupOS os).profile :=
  (show os.profile = (lookupOS os).profile by cases os <;> rfl) ▸ l

def copyOS : OS → Quic.Copy.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def copyLoad (os : OS) (l : Load os.profile) : Load (copyOS os).profile :=
  (show os.profile = (copyOS os).profile by cases os <;> rfl) ▸ l

def heapOS : OS → Quic.HeapAlloc.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def heapLoad (os : OS) (l : Load os.profile) : Load (heapOS os).profile :=
  (show os.profile = (heapOS os).profile by cases os <;> rfl) ▸ l

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers
  x : Input
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

variable {os : OS}

def throughLookup (b : Lookup.Buffers) (s t : Cpu) : Prop :=
  Quic.SetLossTimer.RFC9002.First (Quic.Lookup.X86_64.advance .stream b) (fun u => u.rip = b.ret) s t

def throughAlloc (a : Invocation os) (s t : Cpu) (es : List HeapAlloc.Registered.Event) : Prop :=
  Quic.HeapAlloc.X86_64.Steps a.b.alloc es s t ∧
  t.rip = continuation a.calls.alloc

def throughReset (a : Invocation os) (s t : Cpu) (es : List Event) : Prop :=
  let b := a.b.resetBuffers os.profile
  Quic.StreamResetLocal.X86_64.FullSteps b.entry b.dropEntry (b.receiver os.profile).entry b.heapEntry es s t ∧
  t.rip = b.ret

def throughCopy (a : Invocation os) (s t : Cpu) (es : List Quic.Copy.X86_64.Event) : Prop :=
  Quic.Copy.X86_64.Executes a.b.copy es s t ∧
  (∀ e ∈ es, e.fetch.address ≠ continuation a.calls.copy) ∧
  t.rip = continuation a.calls.copy

def transition (a : Invocation os) (k : Callee) (s t : Cpu) : Prop :=
  match k with
  | .lookup => throughLookup (a.b.lookupBuffers os.profile) s t
  | .alloc => ∃ es, throughAlloc a s t es
  | .copy => ∃ es, throughCopy a s t es
  | .reset => ∃ es, throughReset a s t es

def lookupWitness (a : Invocation os) (s t : Cpu) (es : List Slot.Registered.Obs) : Prop :=
  ∃ d : Quic.Lookup.X86_64.Call (lookupOS os) .stream,
    d.s = s ∧ d.d.b = a.b.lookupBuffers os.profile ∧
    d.d.l = (lookupLoad os a.calls.lookup) ∧ d.d.ch = (lookupLoad os a.calls.slot) ∧
    Slot.Registered.Agrees (lookupValues a.x) d.d.v ∧
    Lookup.Witness (Quic.Lookup.X86_64.model (lookupOS os) .stream) d t es

def allocationWitness (a : Invocation os) (s t : Cpu) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.X86_64.Invocation,
    d.initial = s ∧
    Quic.HeapAlloc.X86_64.buffers a.b.alloc d = a.b.allocBuffers os.profile ∧
    Quic.HeapAlloc.X86_64.LoadedEntry (heapLoad os a.calls.alloc) d ∧ throughAlloc a s t es

def resetWitness (a : Invocation os) (s t : Cpu) (es : List Event) : Prop :=
  ∃ d : Quic.StreamResetLocal.X86_64.Invocation os,
    d.initial = s ∧ d.callee = a.calls.drop ∧ d.heapLoad = a.calls.release ∧
    d.args = a.b.resetBuffers os.profile ∧
    Quic.StreamResetLocal.X86_64.Ready a.calls.reset d ∧
    Quic.StreamResetLocal.X86_64.run a.calls.reset d es t ∧
    Quic.StreamResetLocal.X86_64.allCalls a.calls.reset d es t

def copyWitness (a : Invocation os) (s t : Cpu) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy a s t raw ∧ es = raw.map Quic.Copy.X86_64.registeredAccess ∧
    ∃ d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os a.calls.copy), d.cpu = s ∧
      Quic.Copy.X86_64.permittedEntry (copyOS os) (copyLoad os a.calls.copy) ⟨_, d⟩ ∧
      (Quic.Copy.X86_64.registered (copyOS os)).run (copyLoad os a.calls.copy) ⟨_, d⟩ es t

def coverage (os : OS) : Prop :=
  Equal (Lookup.requirements (Quic.Lookup.X86_64.model (lookupOS os) .stream)) ∧
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.X86_64.registered (heapOS os))) ∧
  Equal (Copy.Registered.requirements (Quic.Copy.X86_64.registered (copyOS os))) ∧
  Equal (StreamResetLocal.Registered.requirements (Quic.StreamResetLocal.X86_64.registered os))

def children (a : Invocation os) : Children Cpu where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .lookup, .lookup es => lookupWitness a s t es
    | .alloc, .alloc es => allocationWitness a s t es
    | .copy, .copy es => copyWitness a s t es
    | .reset, .reset es => resetWitness a s t es
    | _, _ => False
end Quic.OnStreamWrite.X86_64
