import Expected.QuicRefAckedRISCV64Entry
import Expected.QuicRefAckedSites
import Expected.QuicRefStreamRV

noncomputable section

namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

def findCode (l : Load .linuxRV) : Region := ⟨l.actualEntry,66⟩

open Quic.RISCV64.WordRAM

/-- Only the lookup's own data and instruction reads need to remain
    stable during this leaf call. Its output is outside that footprint. -/
def findScope (p : Buffers) (l : Load .linuxRV) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .Load .Data ∧ (inside p.ram v n ∨ inside p.input v n)) ∨
    (access = .InstructionFetch () ∧ inside (findCode l) v n)

structure FindEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) where
  valid : (findCode (d.load .find)).Valid
  state : (buffers a).ram.Disjoint (findCode (d.load .find))
  stack : ((buffers a).stackRead .linuxRV).Disjoint (findCode (d.load .find))
  separate : ((buffers a).code .linuxRV).Disjoint (findCode (d.load .find))
  footprint : Nat → Prop
  ordinary : ∀ s, CallFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (findScope (buffers a) (d.load .find))
  words : ∀ s, CallFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint
    (a.physical ((buffers a).arg .linuxRV + BitVec.ofNat 64 i)).toNat
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  fetch : ∀ s, CallFrame a s → ∀ i ∈ RefStream.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s ((d.load .find).actualEntry + BitVec.ofNat 64 i)
      (RefStream.RISCV64.imageHalf i) (RefStream.RISCV64.imageHalf (i+2))

end Quic.RefAcked.RISCV64
