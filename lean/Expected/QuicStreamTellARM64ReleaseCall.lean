import Expected.QuicStreamTellRelease
import Expected.QuicStreamTellARM64Platform
import Expected.QuicStreamFreeARM64

namespace Quic.StreamTell.ARM64

open Arm64 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def releaseOS : OS → Quic.StreamFree.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def releaseLoad (os : OS) (l : Load os.profile) : Load (releaseOS os).profile :=
  (show os.profile = (releaseOS os).profile by cases os <;> rfl) ▸ l

def releaseCalls (os : OS) (deps : Dependencies os.profile) : Dependencies (releaseOS os).profile :=
  (show os.profile = (releaseOS os).profile by cases os <;> rfl) ▸ deps

structure ReleaseImage {os : OS} (a : Invocation os) (deps : Dependencies os.profile) : Prop where
  span : ReleaseSpan os.profile a.b a.calls deps
  image : ∀ m : Arm64.Memory,
    (∀ r ∈ (releaseArgs os.profile a.b a.calls deps).images os.profile, ∀ v, r.Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    Quic.StreamFree.ARM64.HasImage (a.b.child .release) m ∧
    Quic.HeapFree.ARM64.HasImage deps.send.actualEntry m ∧
    Quic.ConnAt.ARM64.HasImage deps.conn.actualEntry m ∧
    Quic.StreamIndex.ARM64.HasImage deps.index.actualEntry m ∧
    Quic.StreamAt.ARM64.HasImage deps.slot.actualEntry m ∧
    ∀ v n, Quic.HeapFree.Registered.inside ((releaseArgs os.profile a.b a.calls deps).code os.profile) v n → m.canExec v n = true

variable {os : OS}

def releaseRun (a : Invocation os) (deps : Dependencies os.profile) (s t : Arm64.State) : Prop :=
  ∃ es, StreamFree.Registered.Runs Quic.StreamFree.ARM64.engine os.profile (releaseArgs os.profile a.b a.calls deps) s es t

def releaseWitness (a : Invocation os) (deps : Dependencies os.profile) (s t : Arm64.State) (es : ReleaseLog) : Prop :=
  ∃ child : Quic.StreamFree.ARM64.Invocation (releaseOS os), child.initial = s ∧ child.extent = a.b.extent ∧ child.calls = (releaseCalls os deps) ∧
    Quic.StreamFree.ARM64.Loaded (releaseLoad os (a.calls (releaseSite os.profile))) child ∧
    (Quic.StreamFree.ARM64.machine (releaseOS os)).model.run (releaseLoad os (a.calls (releaseSite os.profile))) child es t ∧
    (Quic.StreamFree.ARM64.machine (releaseOS os)).model.callsValid (releaseLoad os (a.calls (releaseSite os.profile))) child es t

def releaseChildren (a : Invocation os) (deps : Dependencies os.profile) (rest : Children Arm64.State) :=
  withRelease rest (releaseRun a deps) (releaseWitness a deps)

end Quic.StreamTell.ARM64
