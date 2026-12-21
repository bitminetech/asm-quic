import Expected.QuicStreamTellHeap
import Expected.QuicStreamTellX86Platform
import Expected.QuicHeapFreeX86

namespace Quic.StreamTell.X86_64

open X86 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def heapOS : OS → Quic.HeapFree.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def heapLoad (os : OS) (l : Load os.profile) : Load (heapOS os).profile :=
  (show os.profile = (heapOS os).profile by cases os <;> rfl) ▸ l

structure HeapImage {os : OS} (a : Invocation os) : Prop where
  span : HeapSpan os.profile a.b
  executable : ∀ v, (heapCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (heapCode os.profile a.b).Contains v → m.read v = a.initial.mem.read v) →
    Quic.HeapFree.X86_64.HasImage (a.b.child .heapFree) m

variable {os : OS}

def throughHeap (a : Invocation os) (s t : Cpu) (es : HeapLog) : Prop :=
  Quic.HeapFree.X86_64.Steps (a.b.child .heapFree) es s t ∧
  (∀ e ∈ es, e.pc ≠ continuation (a.calls (heapSite os.profile))) ∧
  t.rip = continuation (a.calls (heapSite os.profile))

def heapWitness (a : Invocation os) (s t : Cpu) (es : HeapLog) : Prop :=
  throughHeap a s t es ∧
  ∃ d : Quic.HeapFree.X86_64.Invocation, d.initial = s ∧ d.extent = a.b.extent ∧
    d.readable = a.readable ∧ d.writable = a.writable ∧ d.executable = a.executable ∧
    Quic.HeapFree.X86_64.LoadedEntry (a.calls (heapSite os.profile)) d ∧
    (Quic.HeapFree.X86_64.registered (heapOS os)).run (heapLoad os (a.calls (heapSite os.profile))) d es t

def heapRun (a : Invocation os) (s t : Cpu) := ∃ raw, throughHeap a s t raw

def heapChildren (a : Invocation os) (rest : Children Cpu) :=
  withHeap rest (heapRun a) (heapWitness a)

end Quic.StreamTell.X86_64
