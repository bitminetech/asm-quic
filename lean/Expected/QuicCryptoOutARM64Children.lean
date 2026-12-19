import Expected.QuicTlsAppendARM64Aligned
import Expected.QuicCryptoOutARM64Engine
import Expected.QuicCryptoOutEntry
import Expected.QuicHeapAllocARM64

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CryptoOut.Registered

abbrev OS := Quic.HeapAlloc.ARM64.OS

def heapOS : OS → Quic.HeapAlloc.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def heapLoad (os : OS) (l : Load os.profile) : Load (heapOS os).profile :=
  (show os.profile = (heapOS os).profile by cases os <;> rfl) ▸ l

def tlsOS : OS → Quic.TlsAppend.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def tlsLoad (os : OS) (l : Load os.profile) : Load (tlsOS os).profile :=
  (show os.profile = (tlsOS os).profile by cases os <;> rfl) ▸ l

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

def guest (a : Invocation os) (s : State) : Quic.TlsAppend.ARM64.State :=
  ⟨s, a.b.msgSize, []⟩

def throughAppend (a : Invocation os) (s t : State) (es : List Quic.TlsAppend.Access) : Prop :=
  ∃ u, Quic.TlsAppend.ARM64.AlignedRun (os := tlsOS os) (tlsLoad os a.calls.append) (guest a s) es u ∧ u.cpu = t

def transition (a : Invocation os) (k : Callee) (s t : State) : Prop :=
  match k with
  | .alloc => ∃ es, throughAlloc a s t es
  | .append => ∃ es, throughAppend a s t es

def allocationWitness (a : Invocation os) (s t : State) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.ARM64.Invocation,
    d.initial = s ∧
    Quic.HeapAlloc.ARM64.buffers a.b.alloc d = a.b.allocBuffers os.profile ∧
    Quic.HeapAlloc.ARM64.LoadedEntry (heapLoad os a.calls.alloc) d ∧ throughAlloc a s t es

def appendWitness (a : Invocation os) (s t : State) (es : List Quic.TlsAppend.Access) : Prop :=
  Quic.TlsAppend.ARM64.AlignedLoaded (tlsOS os) (tlsLoad os a.calls.append) (guest a s) ∧ throughAppend a s t es

def coverage (os : OS) : Prop :=
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.ARM64.registered (heapOS os))) ∧
  Equal (Quic.TlsAppend.requirements (Quic.TlsAppend.ARM64.registered (tlsOS os)))

def children (a : Invocation os) : Children State where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .alloc, .alloc es => allocationWitness a s t es
    | .append, .transcript es => appendWitness a s t es
    | _, _ => False
end Quic.CryptoOut.ARM64
