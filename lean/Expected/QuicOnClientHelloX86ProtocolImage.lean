import Expected.QuicOnClientHelloX86WordImage
import Expected.QuicOnClientHelloX86Protocol

namespace Quic.OnClientHello.X86_64
open X86
open Quic.OnClientHello.Registered
open Quic.AlpnLibp2p (imageExtent region)

structure ProtocolImage {os : OS} (a : Invocation os) : Prop where
  code : (region (a.b.child .alpn) (imageExtent os.profile)).Valid
  apart : (a.b.stack os.profile).Disjoint (region (a.b.child .alpn) (imageExtent os.profile))
  canonicalCode : ∀ i ∈ Quic.AlpnLibp2p.X86_64.offsets,
    canonical (AlpnLibp2p.address (a.b.child .alpn) i) = true
  image : ∀ s, ImageFrame a s → Quic.AlpnLibp2p.X86_64.HasImage (a.b.child .alpn) s.mem

end Quic.OnClientHello.X86_64
