import Expected.QuicOnEEARM64WordImage
import Expected.QuicOnEEARM64Protocol

namespace Quic.OnEE.ARM64
open Quic.OnEE.Registered
open Quic.AlpnLibp2p (imageExtent region)

structure ProtocolImage {os : OS} (a : Invocation os) : Prop where
  code : (region (a.b.child .alpn) (imageExtent os.profile)).Valid
  apart : (a.b.stack os.profile).Disjoint (region (a.b.child .alpn) (imageExtent os.profile))
  image : ∀ s, ImageFrame a s → Quic.AlpnLibp2p.ARM64.HasImage (a.b.child .alpn) s.mem

end Quic.OnEE.ARM64
