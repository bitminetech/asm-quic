import Expected.QuicStreamAdvanceRISCV64
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveRISCV64Baseline

noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

def listAddress (a : Invocation) : Address :=
  (buffers a).state + BitVec.ofNat 64 (ranges (offsetWord
    (mappedBytesView a.physical a.initial) (buffers a)))

def removalFootprint (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, ((buffers a).stackRead .linuxRV).Contains v ∧
    (a.physical v).toNat = i

def removeContext (a : Invocation) (d : Load .linuxRV) (s : RAMMachine) :
    Quic.RangesRemove.RISCV64.RunContext :=
  ⟨s, d.actualEntry, listAddress a, (buffers a).sp - 32, a.physical, removalFootprint a⟩

/-- Platform grants for the 104-byte ACK table. The current count, caller
    registers, leases and request bytes are established at the call site. -/
structure Services (a : Invocation) (d : Load .linuxRV) : Prop where
  linked : removeLoad a.caller d
  registers : ∀ r ∈ [.x12, .x13, .x14, .x15, .x16, .x17],
    (a.initial.regs.get? r).isSome
  misa : a.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : a.initial.regs.get? .senvcfg = some 0#64
  machine : a.initial.regs.get? .menvcfg = some 0#64
  code : ∀ i < Quic.RangesRemove.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (d.actualEntry + BitVec.ofNat 64 i) =
      Quic.RangesRemove.RISCV64.imageBytes[i]!
  codeProtected : ∀ v, ((buffers a).removal .linuxRV).Contains v →
    a.footprint (a.physical v).toNat
  fetch : ∀ s, CallFrame a s → ∀ off ∈ Quic.RangesRemove.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (d.actualEntry + BitVec.ofNat 64 off)
      (Quic.RangesRemove.RISCV64.halfword off) (Quic.RangesRemove.RISCV64.halfword (off+2))
  physicalFits : (a.physical (listAddress a)).toNat + 104 ≤ 2^64
  linear : ∀ i < 104, a.physical (listAddress a + BitVec.ofNat 64 i) =
    a.physical (listAddress a) + BitVec.ofNat 64 i
  byteWrite : ∀ s, CallFrame a s → OrdinaryByteWrite s (listAddress a) (a.physical (listAddress a))

end Quic.StreamAdvance.RISCV64
