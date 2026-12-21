import Expected.QuicStreamTellCredit
import Expected.QuicStreamTellX86Platform
import Expected.QuicStreamCreditX86_64Baseline

namespace Quic.StreamTell.X86_64

open X86 Quic.Baseline
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def creditOS : OS → Quic.StreamCredit.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def creditLoad (os : OS) (l : Load os.profile) : Load (creditOS os).profile :=
  (show os.profile = (creditOS os).profile by cases os <;> rfl) ▸ l

structure CreditImage {os : OS} (a : Invocation os) : Prop where
  span : CreditSpan os.profile a.b
  executable : ∀ v, (creditCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (creditCode os.profile a.b).Contains v → m.read v = a.initial.mem.read v) →
    Quic.StreamCredit.X86_64.HasImage (a.b.child .credit) m

variable {os : OS}

def creditWitness (a : Invocation os) (s t : Cpu) (es : CreditLog) : Prop :=
  Quic.StreamCredit.X86_64.Loaded (creditOS os) (creditLoad os (a.calls (creditSite os.profile))) s ∧
  (Quic.StreamCredit.X86_64.registered (creditOS os)).run (creditLoad os (a.calls (creditSite os.profile))) s es t

def creditRun (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ es, (Quic.StreamCredit.X86_64.registered (creditOS os)).run (creditLoad os (a.calls (creditSite os.profile))) s es t

def creditChildren (a : Invocation os) (rest : Children Cpu) :=
  withCredit rest (creditRun a) (creditWitness a)

end Quic.StreamTell.X86_64
