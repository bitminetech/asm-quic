import Expected.QuicPacketBuildZeroCall
import Expected.QuicPacketBuildX86Platform
import Expected.QuicZeroX86Baseline

namespace Quic.PacketBuild.X86_64

open X86 Quic.Baseline
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile Public)

def zeroOS : OS → Quic.Zero.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def zeroLoad (os : OS) (l : Load os.profile) : Load (zeroOS os).profile :=
  (show os.profile = (zeroOS os).profile by cases os <;> rfl) ▸ l

structure ZeroImage {os : OS} (a : Invocation os) : Prop where
  valid : (zeroCode os.profile a.b).Valid
  protectedData : ∀ v, (zeroCode os.profile a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (zeroCode os.profile a.b)
  executable : ∀ v, (zeroCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (zeroCode os.profile a.b).Contains v → m.read v = a.initial.mem.read v) →
    Quic.Zero.X86_64.HasImage (a.b.child .clear) m

variable {os : OS}

def throughZero (a : Invocation os) (s t : Cpu) (es : List Quic.Zero.X86_64.Event) : Prop :=
  Quic.Zero.X86_64.Executes (a.b.child .clear) es s t ∧
  (∀ e ∈ es, e.fetch.address ≠ continuation (a.calls (zeroSite os.profile))) ∧
  t.rip = continuation (a.calls (zeroSite os.profile))

def zeroWitness (a : Invocation os) (s t : Cpu) (es : List Zero.Registered.Access) : Prop :=
  ∃ raw, throughZero a s t raw ∧ es = raw.map Quic.Zero.X86_64.registeredAccess ∧
    ∃ d : Quic.Zero.X86_64.Loaded (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))), d.cpu = s ∧
      Quic.Zero.X86_64.permittedEntry (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) ⟨_, d⟩ ∧
      (Quic.Zero.X86_64.registered (zeroOS os)).run (zeroLoad os (a.calls (zeroSite os.profile))) ⟨_, d⟩ es t

def zeroRun (a : Invocation os) (s t : Cpu) := ∃ raw, throughZero a s t raw

def zeroChildren (a : Invocation os) (rest : Children Cpu) :=
  withZero rest (zeroRun a) (zeroWitness a)

end Quic.PacketBuild.X86_64
