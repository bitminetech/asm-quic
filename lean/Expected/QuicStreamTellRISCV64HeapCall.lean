import Expected.QuicStreamTellHeap
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

structure HeapImage (a : Invocation) : Prop where
  span : HeapSpan .linuxRV a.b
  aligned : (a.b.child .heapFree).toNat % 4 = 0
  protectedCode : ∀ v, (heapCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  image : ∀ i, i < Quic.HeapFree.RISCV64.imageBytes.length →
    Quic.HeapFree.RISCV64.mappedRead a.physical a.initial (a.b.child .heapFree + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  fetch : ∀ t, PlatformFrame a t → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    InitialFetchGranules (mapping a t) t (a.b.child .heapFree + BitVec.ofNat 64 off)
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off+2))

def throughHeap (a : Invocation) (s t : RAMMachine) (es : HeapLog) : Prop :=
  Quic.HeapFree.RISCV64.Steps (a.b.child .heapFree) es s t ∧
  (∀ e ∈ es, e.pc ≠ continuation (a.calls (heapSite .linuxRV))) ∧
  t.regs.get? .PC = some (continuation (a.calls (heapSite .linuxRV)))

def heapWitness (a : Invocation) (s t : RAMMachine) (es : HeapLog) : Prop :=
  throughHeap a s t es ∧
  ∃ d : Quic.HeapFree.RISCV64.Invocation, d.initial = s ∧ d.extent = a.b.extent ∧
    d.physical = a.physical ∧ d.footprint = a.footprint ∧
    Quic.HeapFree.RISCV64.LoadedEntry (a.calls (heapSite .linuxRV)) d ∧
    Quic.HeapFree.RISCV64.registered.run (a.calls (heapSite .linuxRV)) d es (d,t)

def heapRun (a : Invocation) (s t : RAMMachine) := ∃ raw, throughHeap a s t raw

def heapChildren (a : Invocation) (rest : Children RAMMachine) :=
  withHeap rest (heapRun a) (heapWitness a)

end Quic.StreamTell.RISCV64
