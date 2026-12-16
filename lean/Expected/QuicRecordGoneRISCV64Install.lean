import Expected.QuicRecordGoneRISCV64Handlers

noncomputable section

namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

variable {l : Load .linuxRV}

structure AckImage (a : Invocation) (d : Children l) : Prop where
  installed : Installed .linuxRV (buffers a) ((ackBuffers (buffers a) d).code .linuxRV)
  image : readsImage (mappedRead a.physical a.initial) (d.load .ack).actualEntry
    (RefAcked.Registered.image .linuxRV)
  protectedCode : ∀ v, ((ackBuffers (buffers a) d).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, CallFrame a s → ∀ off ∈ RefAcked.Registered.rvSites,
    let pc := (d.load .ack).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (RefAcked.RISCV64.halfword off) (RefAcked.RISCV64.halfword (off + 2))

structure LossImage (a : Invocation) (d : Children l) : Prop where
  installed : Installed .linuxRV (buffers a) ((lossBuffers (buffers a) d).code .linuxRV)
  image : readsImage (mappedRead a.physical a.initial) (d.load .loss).actualEntry
    (RefLost.Registered.image .linuxRV)
  protectedCode : ∀ v, ((lossBuffers (buffers a) d).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, CallFrame a s → ∀ off ∈ RefLost.Registered.rvSites,
    let pc := (d.load .loss).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (RefLost.RISCV64.halfword off) (RefLost.RISCV64.halfword (off + 2))

end Quic.RecordGone.RISCV64