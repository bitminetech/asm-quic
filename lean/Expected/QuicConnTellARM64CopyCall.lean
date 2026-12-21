import Expected.QuicConnTellPayload
import Expected.QuicConnTellARM64Platform
import Expected.QuicCopyARM64Baseline

namespace Quic.ConnTell.ARM64

open Arm64 Quic.Baseline
open Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def copyOS : OS → Quic.Copy.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def copyLoad (os : OS) (l : Load os.profile) : Load (copyOS os).profile :=
  (show os.profile = (copyOS os).profile by cases os <;> rfl) ▸ l

structure CopyImage {os : OS} (a : Invocation os) : Prop where
  valid : (copyCode os.profile a.b).Valid
  protectedData : ∀ v, (copyCode os.profile a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (copyCode os.profile a.b)
  image : ∀ m : Memory,
    (∀ v, (copyCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Quic.Copy.ARM64.HasImage (a.b.child .copy) m

variable {os : OS}

def throughCopy (key : Bool) (a : Invocation os) (s t : Arm64.State) (es : List Quic.Copy.ARM64.Event) : Prop :=
  Quic.Copy.ARM64.Executes (a.b.child .copy) es s t ∧
  (∀ e ∈ es, ∀ key, e.1 ≠ continuation (a.calls (copySite os.profile key))) ∧
  t.pc = continuation (a.calls (copySite os.profile key))

def copyWitness (key : Bool) (a : Invocation os) (s t : Arm64.State) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy key a s t raw ∧ es = raw.map Quic.Copy.ARM64.registeredAccess ∧
    Quic.Copy.ARM64.Loaded (copyOS os) (copyLoad os (a.calls (copySite os.profile key))) s ∧
    (Quic.Copy.ARM64.registered (copyOS os)).run (copyLoad os (a.calls (copySite os.profile key))) s es t

def copyRun (a : Invocation os) (s t : Arm64.State) := ∃ key raw, throughCopy key a s t raw

def copyChildren (a : Invocation os) (rest : Children Arm64.State) :=
  withCopy rest (copyRun a) (fun s t es => ∃ key, copyWitness key a s t es)

end Quic.ConnTell.ARM64
