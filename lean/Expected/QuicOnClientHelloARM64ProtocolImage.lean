import Expected.QuicOnClientHelloARM64WordImage
import Expected.QuicOnClientHelloARM64Protocol

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered
open Quic.AlpnLibp2p (imageExtent region)

structure ProtocolImage {os : OS} (a : Invocation os) : Prop where
  code : (region (a.b.child .alpn) (imageExtent os.profile)).Valid
  apart : (a.b.stack os.profile).Disjoint (region (a.b.child .alpn) (imageExtent os.profile))
  image : ∀ s, ImageFrame a s → Quic.AlpnLibp2p.ARM64.HasImage (a.b.child .alpn) s.mem

end Quic.OnClientHello.ARM64
