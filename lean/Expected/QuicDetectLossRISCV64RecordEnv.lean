import Expected.QuicDetectLossRISCV64Invocation
import Expected.QuicDetectLossSites
import Expected.QuicRecordAtRVBaseline
import Expected.QuicDetectLossKids

noncomputable section

namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

def recordCode (l : Load .linuxRV) : Region := ⟨l.actualEntry,44⟩

open Quic.RISCV64.WordRAM

/-- Only the record helper's own data and instruction reads need to remain
    stable during this leaf call. Its output is outside that footprint. -/
def recordScope (p : Buffers) (l : Load .linuxRV) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .Load .Data ∧ (inside ⟨p.work .linuxRV,8⟩ v n ∨ inside p.ram v n)) ∨
    (access = .InstructionFetch () ∧ inside ⟨l.actualEntry,44⟩ v n)

structure RecordEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) where
  valid : (recordCode (d.load .record)).Valid
  state : (buffers a).ram.Disjoint (recordCode (d.load .record))
  stack : ((buffers a).stackRead .linuxRV).Disjoint (recordCode (d.load .record))
  separate : ((buffers a).code .linuxRV).Disjoint (recordCode (d.load .record))
  footprint : Nat → Prop
  ordinary : ∀ s, CallFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (recordScope (buffers a) (d.load .record))
  words : ∀ s, CallFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint
    (a.physical ((buffers a).lookupOut .linuxRV + BitVec.ofNat 64 i)).toNat
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  fetch : ∀ s, CallFrame a s → ∀ i ∈ RecordAt.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s ((d.load .record).actualEntry + BitVec.ofNat 64 i)
      (RecordAt.RISCV64.imageHalf i) (RecordAt.RISCV64.highHalf (mapping a s) (d.load .record).actualEntry i)
  padding : ∀ s, CallFrame a s →
    mappedBytes (mapping a s) ((d.load .record).actualEntry + 42) 2 = 0x0013

end Quic.DetectLoss.Machine.RISCV64
