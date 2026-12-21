import Expected.QuicFramesOutPayload
import Expected.QuicFramesOutRISCV64Platform
import Expected.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.FramesOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile Public)


structure CopyImage (a : Invocation) : Prop where
  valid : (copyCode .linuxRV a.b).Valid
  apart : (a.b.code .linuxRV).Disjoint (copyCode .linuxRV a.b)
  wire : a.b.wire.Disjoint (copyCode .linuxRV a.b)
  aligned : (a.b.child .copy).toNat % 4 = 0
  protectedCode : ∀ v, (copyCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  protectedSource : ∀ v, a.b.payload.Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ t, PlatformFrame a t → ∀ off ∈ Quic.Copy.RISCV64.sites,
    InitialFetchGranules (mapping a t) t (a.b.child .copy + BitVec.ofNat 64 off)
      (Quic.Copy.RISCV64.halfword off) (Quic.Copy.RISCV64.halfword (off+2))

end Quic.FramesOut.RISCV64
