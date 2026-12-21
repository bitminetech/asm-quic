import Expected.QuicStreamTellHeap
import Expected.QuicStreamTellARM64Platform
import Expected.QuicHeapFreeARM64

namespace Quic.StreamTell.ARM64

open Arm64 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def heapOS : OS → Quic.HeapFree.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def heapLoad (os : OS) (l : Load os.profile) : Load (heapOS os).profile :=
  (show os.profile = (heapOS os).profile by cases os <;> rfl) ▸ l

structure HeapImage {os : OS} (a : Invocation os) : Prop where
  span : HeapSpan os.profile a.b
  image : ∀ m : Arm64.Memory,
    (∀ v, (heapCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    Quic.HeapFree.ARM64.HasImage (a.b.child .heapFree) m

variable {os : OS}

def throughHeap (a : Invocation os) (s t : Arm64.State) (es : HeapLog) : Prop :=
  Quic.HeapFree.ARM64.Steps (a.b.child .heapFree) es s t ∧
  (∀ e ∈ es, e.pc ≠ continuation (a.calls (heapSite os.profile))) ∧
  t.pc = continuation (a.calls (heapSite os.profile))

def heapWitness (a : Invocation os) (s t : Arm64.State) (es : HeapLog) : Prop :=
  throughHeap a s t es ∧
  ∃ d : Quic.HeapFree.ARM64.Invocation, d.initial = s ∧ d.extent = a.b.extent ∧
    Quic.HeapFree.ARM64.LoadedEntry (a.calls (heapSite os.profile)) d ∧
    (Quic.HeapFree.ARM64.registered (heapOS os)).run (heapLoad os (a.calls (heapSite os.profile))) d es t

def heapRun (a : Invocation os) (s t : Arm64.State) := ∃ raw, throughHeap a s t raw

def heapChildren (a : Invocation os) (rest : Children Arm64.State) :=
  withHeap rest (heapRun a) (heapWitness a)

end Quic.StreamTell.ARM64
