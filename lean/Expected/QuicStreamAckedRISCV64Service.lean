import Expected.QuicStreamAckedRISCV64Insert
import Expected.QuicStreamAckedMotion
import Expected.QuicStreamAdvanceRISCV64Complete


noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

variable {l : Load .linuxRV} {d : Children l}

structure MoveEnv (a : Invocation) (eng : Engines d (buffers a)) : Prop where
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  body : ∀ b, readsImage (mappedRead a.physical a.initial) (d.load (moveSite b)).actualEntry
    (StreamAdvance.Registered.fetchImage .linuxRV)
  heap : ∀ i < HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (eng.heap.actualEntry + BitVec.ofNat 64 i) =
      HeapFree.RISCV64.imageBytes[i]!
  remove : ∀ i < RangesRemove.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (eng.remove.actualEntry + BitVec.ofNat 64 i) =
      RangesRemove.RISCV64.imageBytes[i]!
  protectedText : ∀ b v, let c := moveLayout (buffers a) .linuxRV b
    (c.code .linuxRV).Contains v ∨ (c.callee .linuxRV).Contains v ∨
    (c.removal .linuxRV).Contains v → a.footprint (a.physical v).toNat
  bodyAligned : ∀ b, (d.load (moveSite b)).actualEntry.toNat % 4 = 0
  heapAligned : eng.heap.actualEntry.toNat % 4 = 0
  bodyFetch : ∀ b s, CallFrame a s → ∀ off ∈ StreamAdvance.Registered.rvSites,
    InitialFetchGranules (mapping a s) s ((d.load (moveSite b)).actualEntry + BitVec.ofNat 64 off)
      (StreamAdvance.RISCV64.halfword off) (StreamAdvance.RISCV64.halfword (off+2))
  heapFetch : ∀ s, CallFrame a s → ∀ off ∈ HeapFree.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (eng.heap.actualEntry + BitVec.ofNat 64 off)
      (HeapFree.RISCV64.halfword off) (HeapFree.RISCV64.halfword (off+2))
  removeFetch : ∀ s, CallFrame a s → ∀ off ∈ RangesRemove.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (eng.remove.actualEntry + BitVec.ofNat 64 off)
      (RangesRemove.RISCV64.halfword off) (RangesRemove.RISCV64.halfword (off+2))

def moveArgs (a : Invocation) (eng : Engines d (buffers a)) (b : Bool) (s : RAMMachine) :
    StreamAdvance.Registered.Buffers :=
  ⟨(d.load (moveSite b)).actualEntry,eng.heap.actualEntry,
    reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.extent⟩

def mover (a : Invocation) (eng : Engines d (buffers a)) (b : Bool) (s : RAMMachine)
    (i : StreamAdvance.Registered.Input (mappedBytesView a.physical s) (moveArgs a eng b s)) :
    StreamAdvance.RISCV64.Invocation :=
  ⟨s,d.load (moveSite b),eng.heap,a.extent,a.physical,a.footprint,i⟩

end Quic.StreamAcked.RISCV64
