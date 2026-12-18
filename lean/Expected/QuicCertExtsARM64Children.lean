import Expected.QuicDerNextARM64Aligned
import Expected.QuicExtUnderstoodARM64Baseline
import Expected.QuicCertExtsARM64Engine

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

abbrev OS := Quic.DerNext.ARM64.OS

def policyOS : OS → Quic.ExtUnderstood.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def policyLoad (os : OS) (l : Load os.profile) : Load (policyOS os).profile := by
  cases os <;> exact l

def children (os : OS) (l : Calls os.profile) : Children State where
  run k s t := match k with
    | .der => ∃ j es, s.readReg64 .lr = DerNext.callReturn (l.der j) ∧
      (Quic.DerNext.ARM64.alignedModel os).run (l.der j) s es t
    | .policy => ∃ es, (Quic.ExtUnderstood.ARM64.registered (policyOS os)).run
      (policyLoad os l.policy) s es t
  witness k s t obs := match k with
    | .der => ∃ j es, obs = .der es ∧ Quic.DerNext.ARM64.AlignedLoaded os (l.der j) s ∧
      (Quic.DerNext.ARM64.alignedModel os).run (l.der j) s es t ∧
      Equal (DerNext.requirements (Quic.DerNext.ARM64.alignedModel os))
    | .policy => ∃ es, obs = .policy es ∧
      Quic.ExtUnderstood.ARM64.Loaded (policyOS os) (policyLoad os l.policy) s ∧
      (Quic.ExtUnderstood.ARM64.registered (policyOS os)).run (policyLoad os l.policy) s es t ∧
      Equal (ExtUnderstood.requirements (Quic.ExtUnderstood.ARM64.registered (policyOS os)))

end Quic.CertExts.ARM64
