import Expected.QuicSegmentAddARM64Engine
import Expected.QuicSegmentAddEntry
import Expected.QuicHeapAllocARM64

namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.SegmentAdd.Registered

abbrev OS := Quic.HeapAlloc.ARM64.OS

def heapOS : OS → Quic.HeapAlloc.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def heapLoad (os : OS) (l : Load os.profile) : Load (heapOS os).profile :=
  (show os.profile = (heapOS os).profile by cases os <;> rfl) ▸ l

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers
  x : Input

variable {os : OS}

def throughAlloc (a : Invocation os) (s t : State) (es : List HeapAlloc.Registered.Event) : Prop :=
  Quic.HeapAlloc.ARM64.Steps a.b.alloc es s t ∧
  t.pc = continuation a.calls.alloc

def transition (a : Invocation os) (k : Callee) (s t : State) : Prop :=
  match k with
  | .alloc => ∃ es, throughAlloc a s t es

def allocationWitness (a : Invocation os) (s t : State) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.ARM64.Invocation,
    d.initial = s ∧
    Quic.HeapAlloc.ARM64.buffers a.b.alloc d = a.b.allocBuffers os.profile ∧
    Quic.HeapAlloc.ARM64.LoadedEntry (heapLoad os a.calls.alloc) d ∧ throughAlloc a s t es

def coverage (os : OS) : Prop :=
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.ARM64.registered (heapOS os)))

def children (a : Invocation os) : Children State where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .alloc, .alloc es => allocationWitness a s t es
    | _, _ => False
end Quic.SegmentAdd.ARM64
