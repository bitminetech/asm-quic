import Expected.QuicDiscardSpaceFree
import Expected.QuicDiscardSpaceRISCV64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

structure FreeEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) : Prop where
  text : FreeText (buffers a) d HeapFree.RISCV64.imageBytes.length

  code : ∀ k : BufferKind, ∀ i < HeapFree.RISCV64.imageBytes.length,
    let v := (d.load k.site).actualEntry + BitVec.ofNat 64 i
    a.footprint (a.physical v).toNat ∧
      mappedRead a.physical a.initial v = HeapFree.RISCV64.imageBytes[i]!
  fetch : ∀ k : BufferKind, ∀ s, CallFrame a s → ∀ off ∈ HeapFree.RISCV64.sites,
    let pc := (d.load k.site).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (HeapFree.RISCV64.halfword off)
      (HeapFree.RISCV64.halfword (off+2))
end Quic.DiscardSpace.Machine.RISCV64
