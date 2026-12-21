import Expected.QuicPacketBuildZeroCall
import Expected.QuicPacketBuildARM64Platform
import Expected.QuicZeroARM64Baseline

namespace Quic.PacketBuild.ARM64

open Arm64 Quic.Baseline
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile Public)

def zeroOS : OS → Quic.Zero.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def zeroLoad (os : OS) (l : Load os.profile) : Load (zeroOS os).profile :=
  (show os.profile = (zeroOS os).profile by cases os <;> rfl) ▸ l

structure ZeroImage {os : OS} (a : Invocation os) : Prop where
  valid : (zeroCode os.profile a.b).Valid
  protectedData : ∀ v, (zeroCode os.profile a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (zeroCode os.profile a.b)
  image : ∀ m : Memory,
    (∀ v, (zeroCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Quic.Zero.ARM64.HasImage (a.b.child .clear) m

variable {os : OS}

def throughZero (a : Invocation os) (s t : Arm64.State) (es : List Quic.Zero.ARM64.Event) : Prop :=
  Quic.Zero.ARM64.Executes (a.b.child .clear) es s t ∧
  (∀ e ∈ es, e.1 ≠ continuation (a.calls (zeroSite os.profile))) ∧
  t.pc = continuation (a.calls (zeroSite os.profile))

def zeroWitness (a : Invocation os) (s t : Arm64.State) (es : List Zero.Registered.Access) : Prop :=
  ∃ raw, throughZero a s t raw ∧ es = raw.map Quic.Zero.ARM64.registeredAccess ∧
    Quic.Zero.ARM64.Loaded (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) s ∧
    (Quic.Zero.ARM64.registered (zeroOS os)).run (zeroLoad os (a.calls (zeroSite os.profile))) s es t

def zeroRun (a : Invocation os) (s t : Arm64.State) := ∃ raw, throughZero a s t raw

def zeroChildren (a : Invocation os) (rest : Children Arm64.State) :=
  withZero rest (zeroRun a) (zeroWitness a)

end Quic.PacketBuild.ARM64
