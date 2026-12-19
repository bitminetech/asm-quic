import Expected.QuicDiscardSpaceRISCV64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceRV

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

def spaceCode (l : Load .linuxRV) : Region := ⟨l.actualEntry,20⟩

open Quic.RISCV64.WordRAM

/-- Only the space helper's own data and instruction reads need to remain
    stable during this leaf call. Its output is outside that footprint. -/
def spaceScope (p : Buffers) (l : Load .linuxRV) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .Load .Data ∧ inside ⟨(p.request + 8),8⟩ v n) ∨
    (access = .InstructionFetch () ∧ inside ⟨l.actualEntry,22⟩ v n)

structure SpaceEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) where
  padded : (Region.mk (d.load .space).actualEntry 22).Valid
  valid : (spaceCode (d.load .space)).Valid
  state : (buffers a).ram.Disjoint (spaceCode (d.load .space))
  stack : ((buffers a).stackRead .linuxRV).Disjoint (spaceCode (d.load .space))
  separate : ((buffers a).code .linuxRV).Disjoint (spaceCode (d.load .space))
  footprint : Nat → Prop
  ordinary : ∀ s, CallFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (spaceScope (buffers a) (d.load .space))
  words : ∀ s, CallFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint
    (a.physical ((buffers a).arg .linuxRV + BitVec.ofNat 64 i)).toNat
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  fetch : ∀ s, CallFrame a s → ∀ i ∈ Space.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s ((d.load .space).actualEntry + BitVec.ofNat 64 i)
      (Space.RISCV64.imageHalf i) (Space.RISCV64.imageHalf (i+2))

end Quic.DiscardSpace.Machine.RISCV64
