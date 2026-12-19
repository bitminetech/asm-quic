import Expected.QuicTlsAppendX86_64Aligned
import Expected.QuicCryptoOutX86Engine
import Expected.QuicCryptoOutEntry
import Expected.QuicHeapAllocX86

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CryptoOut.Registered

abbrev OS := Quic.HeapAlloc.X86_64.OS

def heapOS : OS → Quic.HeapAlloc.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def heapLoad (os : OS) (l : Load os.profile) : Load (heapOS os).profile :=
  (show os.profile = (heapOS os).profile by cases os <;> rfl) ▸ l

def tlsOS : OS → Quic.TlsAppend.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def tlsLoad (os : OS) (l : Load os.profile) : Load (tlsOS os).profile :=
  (show os.profile = (tlsOS os).profile by cases os <;> rfl) ▸ l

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

def throughAlloc (a : Invocation os) (s t : Cpu) (es : List HeapAlloc.Registered.Event) : Prop :=
  Quic.HeapAlloc.X86_64.Steps a.b.alloc es s t ∧
  t.rip = continuation a.calls.alloc

def guest (a : Invocation os) (s : Cpu) : Quic.TlsAppend.X86_64.State :=
  ⟨s, a.b.msgSize, a.readable, a.writable, a.executable, []⟩

def throughAppend (a : Invocation os) (s t : Cpu) (es : List Quic.TlsAppend.Access) : Prop :=
  ∃ u, Quic.TlsAppend.X86_64.AlignedRun (os := tlsOS os) (tlsLoad os a.calls.append) (guest a s) es u ∧ u.cpu = t

def transition (a : Invocation os) (k : Callee) (s t : Cpu) : Prop :=
  match k with
  | .alloc => ∃ es, throughAlloc a s t es
  | .append => ∃ es, throughAppend a s t es

def allocationWitness (a : Invocation os) (s t : Cpu) (es : List HeapAlloc.Registered.Event) : Prop :=
  ∃ d : Quic.HeapAlloc.X86_64.Invocation,
    d.initial = s ∧
    Quic.HeapAlloc.X86_64.buffers a.b.alloc d = a.b.allocBuffers os.profile ∧
    Quic.HeapAlloc.X86_64.LoadedEntry (heapLoad os a.calls.alloc) d ∧ throughAlloc a s t es

def appendWitness (a : Invocation os) (s t : Cpu) (es : List Quic.TlsAppend.Access) : Prop :=
  Quic.TlsAppend.X86_64.AlignedLoaded (tlsOS os) (tlsLoad os a.calls.append) (guest a s) ∧ throughAppend a s t es

def coverage (os : OS) : Prop :=
  Equal (HeapAlloc.Registered.requirements (Quic.HeapAlloc.X86_64.registered (heapOS os))) ∧
  Equal (Quic.TlsAppend.requirements (Quic.TlsAppend.X86_64.registered (tlsOS os)))

def children (a : Invocation os) : Children Cpu where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .alloc, .alloc es => allocationWitness a s t es
    | .append, .transcript es => appendWitness a s t es
    | _, _ => False
end Quic.CryptoOut.X86_64
