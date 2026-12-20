import Expected.QuicOnClientHelloARM64WordImage
import Expected.QuicOnClientHelloARM64Signature

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered
open Quic.SigalgsOk (imageExtent region)

structure SignatureImage {os : OS} (a : Invocation os) : Prop where
  code : (region (a.b.child .signature) (imageExtent os.profile)).Valid
  apart : (a.b.stack os.profile).Disjoint (region (a.b.child .signature) (imageExtent os.profile))
  image : ∀ s, ImageFrame a s → Quic.SigalgsOk.ARM64.HasImage (a.b.child .signature) s.mem

end Quic.OnClientHello.ARM64
