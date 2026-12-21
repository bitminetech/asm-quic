import Expected.QuicStreamTellPayload
import Expected.QuicStreamTellX86Platform
import Expected.QuicCopyX86Baseline

namespace Quic.StreamTell.X86_64

open X86 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def copyOS : OS → Quic.Copy.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def copyLoad (os : OS) (l : Load os.profile) : Load (copyOS os).profile :=
  (show os.profile = (copyOS os).profile by cases os <;> rfl) ▸ l

structure CopyImage {os : OS} (a : Invocation os) : Prop where
  valid : (copyCode os.profile a.b).Valid
  protectedData : ∀ v, (copyCode os.profile a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (copyCode os.profile a.b)
  executable : ∀ v, (copyCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (copyCode os.profile a.b).Contains v → m.read v = a.initial.mem.read v) →
    Quic.Copy.X86_64.HasImage (a.b.child .copy) m

variable {os : OS}

def throughCopy (a : Invocation os) (s t : Cpu) (es : List Quic.Copy.X86_64.Event) : Prop :=
  Quic.Copy.X86_64.Executes (a.b.child .copy) es s t ∧
  (∀ e ∈ es, e.fetch.address ≠ continuation (a.calls (copySite os.profile))) ∧
  t.rip = continuation (a.calls (copySite os.profile))

def copyWitness (a : Invocation os) (s t : Cpu) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy a s t raw ∧ es = raw.map Quic.Copy.X86_64.registeredAccess ∧
    ∃ d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os (a.calls (copySite os.profile))), d.cpu = s ∧
      Quic.Copy.X86_64.permittedEntry (copyOS os) (copyLoad os (a.calls (copySite os.profile))) ⟨_, d⟩ ∧
      (Quic.Copy.X86_64.registered (copyOS os)).run (copyLoad os (a.calls (copySite os.profile))) ⟨_, d⟩ es t

def copyRun (a : Invocation os) (s t : Cpu) := ∃ raw, throughCopy a s t raw

def copyChildren (a : Invocation os) (rest : Children Cpu) :=
  withCopy rest (copyRun a) (copyWitness a)

end Quic.StreamTell.X86_64
