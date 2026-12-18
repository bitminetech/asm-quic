import Expected.QuicDerNextX86_64Aligned
import Expected.QuicExtUnderstoodX86_64Baseline
import Expected.QuicCertExtsX86Engine

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

abbrev OS := Quic.DerNext.X86_64.OS

def policyOS : OS → Quic.ExtUnderstood.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def policyLoad (os : OS) (l : Load os.profile) : Load (policyOS os).profile := by
  cases os <;> exact l

def children (os : OS) (l : Calls os.profile) : Children Cpu where
  run k s t := match k with
    | .der => ∃ j es, s.mem.readSize .q s.regs.rsp = DerNext.callReturn (l.der j) ∧
      (Quic.DerNext.X86_64.alignedModel os).run (l.der j) s es t
    | .policy => ∃ es, (Quic.ExtUnderstood.X86_64.registered (policyOS os)).run
      (policyLoad os l.policy) s es t
  witness k s t obs := match k with
    | .der => ∃ j es, obs = .der es ∧ Quic.DerNext.X86_64.AlignedLoaded os (l.der j) s ∧
      (Quic.DerNext.X86_64.alignedModel os).run (l.der j) s es t ∧
      Equal (DerNext.requirements (Quic.DerNext.X86_64.alignedModel os))
    | .policy => ∃ es, obs = .policy es ∧
      Quic.ExtUnderstood.X86_64.Loaded (policyOS os) (policyLoad os l.policy) s ∧
      (Quic.ExtUnderstood.X86_64.registered (policyOS os)).run (policyLoad os l.policy) s es t ∧
      Equal (ExtUnderstood.requirements (Quic.ExtUnderstood.X86_64.registered (policyOS os)))

end Quic.CertExts.X86_64
