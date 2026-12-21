import Expected.QuicConnTellPayload
import Expected.QuicConnTellX86Platform
import Expected.QuicCopyX86Baseline

namespace Quic.ConnTell.X86_64

open X86 Quic.Baseline
open Quic.ConnTell.Registered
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

def throughCopy (key : Bool) (a : Invocation os) (s t : Cpu) (es : List Quic.Copy.X86_64.Event) : Prop :=
  Quic.Copy.X86_64.Executes (a.b.child .copy) es s t ∧
  (∀ e ∈ es, ∀ key, e.fetch.address ≠ continuation (a.calls (copySite os.profile key))) ∧
  t.rip = continuation (a.calls (copySite os.profile key))

def copyWitness (key : Bool) (a : Invocation os) (s t : Cpu) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy key a s t raw ∧ es = raw.map Quic.Copy.X86_64.registeredAccess ∧
    ∃ d : Quic.Copy.X86_64.Loaded (copyOS os) (copyLoad os (a.calls (copySite os.profile key))), d.cpu = s ∧
      Quic.Copy.X86_64.permittedEntry (copyOS os) (copyLoad os (a.calls (copySite os.profile key))) ⟨_, d⟩ ∧
      (Quic.Copy.X86_64.registered (copyOS os)).run (copyLoad os (a.calls (copySite os.profile key))) ⟨_, d⟩ es t

def copyRun (a : Invocation os) (s t : Cpu) := ∃ key raw, throughCopy key a s t raw

def copyChildren (a : Invocation os) (rest : Children Cpu) :=
  withCopy rest (copyRun a) (fun s t es => ∃ key, copyWitness key a s t es)

end Quic.ConnTell.X86_64
