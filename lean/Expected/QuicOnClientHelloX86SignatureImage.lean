import Expected.QuicOnClientHelloX86WordImage
import Expected.QuicOnClientHelloX86Signature

namespace Quic.OnClientHello.X86_64
open X86
open Quic.OnClientHello.Registered
open Quic.SigalgsOk (imageExtent region)

structure SignatureImage {os : OS} (a : Invocation os) : Prop where
  code : (region (a.b.child .signature) (imageExtent os.profile)).Valid
  apart : (a.b.stack os.profile).Disjoint (region (a.b.child .signature) (imageExtent os.profile))
  canonicalCode : ∀ i ∈ Quic.SigalgsOk.X86_64.offsets,
    canonical (SigalgsOk.address (a.b.child .signature) i) = true
  image : ∀ s, ImageFrame a s → Quic.SigalgsOk.X86_64.HasImage (a.b.child .signature) s.mem

end Quic.OnClientHello.X86_64
