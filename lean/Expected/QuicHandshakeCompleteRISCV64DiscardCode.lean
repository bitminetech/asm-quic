import Expected.QuicHandshakeCompleteRISCV64Invocation
import Expected.QuicHandshakeCompleteDiscard
import Expected.QuicDiscardSpaceRISCV64Invocation

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

structure DiscardCode {l : Load .linuxRV} (a : Invocation) (d : Children l) : Prop where
  text : DiscardText (buffers a) d
  child : DiscardSpace.Registered.readsImage (mappedRead a.physical a.initial) (d.load .discard).actualEntry
    (DiscardSpace.Registered.fetchImage .linuxRV)
  protectedCode : ∀ v, ((discardBuffers (buffers a) d).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ m, CallFrame a m → ∀ off ∈ DiscardSpace.Registered.rvSites,
    let pc := (d.load .discard).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a m) m pc (DiscardSpace.Machine.RISCV64.halfword off)
      (DiscardSpace.Machine.RISCV64.halfword (off + 2))

end Quic.HandshakeComplete.Machine.RISCV64
