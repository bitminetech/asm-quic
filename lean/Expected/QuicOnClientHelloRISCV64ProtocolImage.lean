import Expected.QuicOnClientHelloRISCV64Protocol

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.OnClientHello.Registered
open Quic.AlpnLibp2p (region address)

structure ProtocolImage (a : Invocation) : Prop where
  code : (region (a.b.child .alpn) 152).Valid
  apart : (a.b.stack .linuxRV).Disjoint (region (a.b.child .alpn) 152)
  image : ∀ s, PlatformFrame a s → ∀ i < AlpnLibp2p.RISCV64.bytes.length,
    (mapping a s).byteAt (address (a.b.child .alpn) i) = AlpnLibp2p.RISCV64.bytes[i]! ∧
    a.footprint (a.physical (address (a.b.child .alpn) i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame (protocolFootprint a) s t →
    ∀ i ∈ AlpnLibp2p.RISCV64.offsets,
      InitialFetchGranules (mapping a t) t (address (a.b.child .alpn) i)
        (AlpnLibp2p.RISCV64.halfword i) (AlpnLibp2p.RISCV64.halfword (i+2))
  stableRead : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame (protocolFootprint a) s t →
    ∀ v n, canRead a.b v n → (∀ i < n, protocolFootprint a (a.physical (address v i)).toNat) →
      OrdinaryRead (mapping a s) s v n (.Load .Data) →
      OrdinaryRead (mapping a t) t v n (.Load .Data) ∧
        (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  stableWord : ∀ s, PlatformFrame a s → StableWordRAM s (protocolFootprint a)

end Quic.OnClientHello.RISCV64
