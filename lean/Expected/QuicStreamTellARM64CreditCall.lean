import Expected.QuicStreamTellCredit
import Expected.QuicStreamTellARM64Platform
import Expected.QuicStreamCreditARM64Baseline

namespace Quic.StreamTell.ARM64

open Arm64 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def creditOS : OS → Quic.StreamCredit.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def creditLoad (os : OS) (l : Load os.profile) : Load (creditOS os).profile :=
  (show os.profile = (creditOS os).profile by cases os <;> rfl) ▸ l

structure CreditImage {os : OS} (a : Invocation os) : Prop where
  span : CreditSpan os.profile a.b
  image : ∀ m : Arm64.Memory,
    (∀ v, (creditCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    Quic.StreamCredit.ARM64.HasImage (a.b.child .credit) m

variable {os : OS}

def creditWitness (a : Invocation os) (s t : Arm64.State) (es : CreditLog) : Prop :=
  Quic.StreamCredit.ARM64.Loaded (creditOS os) (creditLoad os (a.calls (creditSite os.profile))) s ∧
  (Quic.StreamCredit.ARM64.registered (creditOS os)).run (creditLoad os (a.calls (creditSite os.profile))) s es t

def creditRun (a : Invocation os) (s t : Arm64.State) : Prop :=
  ∃ es, (Quic.StreamCredit.ARM64.registered (creditOS os)).run (creditLoad os (a.calls (creditSite os.profile))) s es t

def creditChildren (a : Invocation os) (rest : Children Arm64.State) :=
  withCredit rest (creditRun a) (creditWitness a)

end Quic.StreamTell.ARM64
