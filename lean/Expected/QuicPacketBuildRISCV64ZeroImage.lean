import Expected.QuicPacketBuildZeroCall
import Expected.QuicPacketBuildRISCV64Platform
import Expected.QuicZeroRISCV64Baseline

noncomputable section
namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile Public)


structure ZeroImage (a : Invocation) : Prop where
  valid : (zeroCode .linuxRV a.b).Valid
  apart : (a.b.code .linuxRV).Disjoint (zeroCode .linuxRV a.b)
  record : a.b.record.Disjoint (zeroCode .linuxRV a.b)
  aligned : (a.b.child .clear).toNat % 4 = 0
  protectedCode : ∀ v, (zeroCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ t, PlatformFrame a t → ∀ off ∈ Quic.Zero.RISCV64.sites,
    InitialFetchGranules (mapping a t) t (a.b.child .clear + BitVec.ofNat 64 off)
      (Quic.Zero.RISCV64.halfword off) (Quic.Zero.RISCV64.halfword (off+2))

end Quic.PacketBuild.RISCV64
