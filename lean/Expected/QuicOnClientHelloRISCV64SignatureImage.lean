import Expected.QuicOnClientHelloRISCV64Signature

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.OnClientHello.Registered
open Quic.SigalgsOk (region address)

structure SignatureImage (a : Invocation) : Prop where
  code : (region (a.b.child .signature) 82).Valid
  apart : (a.b.stack .linuxRV).Disjoint (region (a.b.child .signature) 82)
  image : ∀ s, PlatformFrame a s → ∀ i < SigalgsOk.RISCV64.fetchBytes.length,
    (mapping a s).byteAt (address (a.b.child .signature) i) = SigalgsOk.RISCV64.fetchBytes[i]! ∧
    a.footprint (a.physical (address (a.b.child .signature) i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame (signatureFootprint a) s t →
    ∀ i ∈ SigalgsOk.RISCV64.sites,
      InitialFetchGranules (mapping a s) t (address (a.b.child .signature) i)
        (SigalgsOk.RISCV64.halfword i) (SigalgsOk.RISCV64.halfword (i+2))
  stableRead : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame (signatureFootprint a) s t →
    ∀ v n, canRead a.b v n → (∀ i < n, signatureFootprint a (a.physical (address v i)).toNat) →
      OrdinaryRead (mapping a s) s v n (.Load .Data) →
      OrdinaryRead (mapping a t) t v n (.Load .Data) ∧
        (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  stableWord : ∀ s, PlatformFrame a s → StableWordRAM s (signatureFootprint a)

end Quic.OnClientHello.RISCV64
