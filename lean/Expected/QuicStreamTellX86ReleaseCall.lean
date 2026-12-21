import Expected.QuicStreamTellRelease
import Expected.QuicStreamTellX86Platform
import Expected.QuicStreamFreeX86

namespace Quic.StreamTell.X86_64

open X86 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def releaseOS : OS → Quic.StreamFree.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def releaseLoad (os : OS) (l : Load os.profile) : Load (releaseOS os).profile :=
  (show os.profile = (releaseOS os).profile by cases os <;> rfl) ▸ l

def releaseCalls (os : OS) (deps : Dependencies os.profile) : Dependencies (releaseOS os).profile :=
  (show os.profile = (releaseOS os).profile by cases os <;> rfl) ▸ deps

structure ReleaseImage {os : OS} (a : Invocation os) (deps : Dependencies os.profile) : Prop where
  span : ReleaseSpan os.profile a.b a.calls deps
  executable : ∀ r ∈ (releaseArgs os.profile a.b a.calls deps).images os.profile, ∀ v, r.Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ r ∈ (releaseArgs os.profile a.b a.calls deps).images os.profile, ∀ v, r.Contains v → m.read v = a.initial.mem.read v) →
    StreamFree.Registered.readsImage m.read (a.b.child .release) StreamFree.Registered.x86Image ∧
    Quic.HeapFree.X86_64.HasImage deps.send.actualEntry m ∧
    Quic.ConnAt.X86_64.memoryImage deps.conn.actualEntry m = Quic.ConnAt.Registered.image os.profile ∧
    Quic.StreamIndex.X86_64.memoryImage deps.index.actualEntry m = Quic.StreamIndex.Registered.image os.profile ∧
    Quic.StreamAt.X86_64.memoryImage deps.slot.actualEntry m = Quic.StreamAt.Registered.image os.profile

variable {os : OS}

def releaseRun (a : Invocation os) (deps : Dependencies os.profile) (s t : Cpu) : Prop :=
  ∃ es, StreamFree.Registered.Runs Quic.StreamFree.X86_64.engine os.profile (releaseArgs os.profile a.b a.calls deps) s es t

def releaseWitness (a : Invocation os) (deps : Dependencies os.profile) (s t : Cpu) (es : ReleaseLog) : Prop :=
  ∃ child : Quic.StreamFree.X86_64.Invocation (releaseOS os), child.initial = s ∧ child.extent = a.b.extent ∧ child.calls = (releaseCalls os deps) ∧
    child.readable = a.readable ∧ child.writable = a.writable ∧ child.executable = a.executable ∧
    Quic.StreamFree.X86_64.Loaded (releaseLoad os (a.calls (releaseSite os.profile))) child ∧
    (Quic.StreamFree.X86_64.machine (releaseOS os)).model.run (releaseLoad os (a.calls (releaseSite os.profile))) child es t ∧
    (Quic.StreamFree.X86_64.machine (releaseOS os)).model.callsValid (releaseLoad os (a.calls (releaseSite os.profile))) child es t

def releaseChildren (a : Invocation os) (deps : Dependencies os.profile) (rest : Children Cpu) :=
  withRelease rest (releaseRun a deps) (releaseWitness a deps)

end Quic.StreamTell.X86_64
