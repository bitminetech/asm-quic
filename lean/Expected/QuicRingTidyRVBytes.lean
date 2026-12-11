import Expected.QuicRingTidyRVFull
import Expected.QuicRingTidyByteBridge

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def physicalRead (s : RAMMachine) (a : Address) : BitVec 8 :=
  (s.mem[a.toNat]?).getD 0

structure VirtualBytes (c : Call) where
  physical : Address → Address
  visible : Address → Bool
  initial : ∀ a, visible a = true → physicalRead c.entry (physical a) = c.mapping.byteAt a
  headBytes : ∀ i, i < 8 →
    let a := c.metadata + 8 + BitVec.ofNat 64 i
    visible a = true ∧ physical a = c.headPhysical + BitVec.ofNat 64 i
  countBytes : ∀ i, i < 8 →
    let a := c.metadata + 16 + BitVec.ofNat 64 i
    visible a = true ∧ physical a = c.countPhysical + BitVec.ofNat 64 i
  outsideHead : ∀ a, visible a = true →
    (∀ i, i < 8 → a ≠ c.metadata + 8 + BitVec.ofNat 64 i) →
    ∀ i, i < 8 → physical a ≠ c.headPhysical + BitVec.ofNat 64 i
  outsideCount : ∀ a, visible a = true →
    (∀ i, i < 8 → a ≠ c.metadata + 16 + BitVec.ofNat 64 i) →
    ∀ i, i < 8 → physical a ≠ c.countPhysical + BitVec.ofNat 64 i

def VirtualBytes.read {c : Call} (view : VirtualBytes c) (s : RAMMachine) : MachineBytes :=
  fun a => if view.visible a then physicalRead s (view.physical a) else c.mapping.byteAt a

def ByteCorrespondenceExpected : Prop :=
  ∀ (c : Call) (view : VirtualBytes c) (metaExtent recordExtent : Nat),
    let bytes := extractBytes c.mapping.byteAt
    FullEntry c →
    Layout c.metadata.toNat c.records.toNat metaExtent recordExtent
      (loadWord bytes c.metadata.toNat) (loadWord bytes (c.metadata.toNat + 8))
      (loadWord bytes (c.metadata.toNat + 16)) →
    ∃ steps after, c.run.run c.entry = .ok (some steps) after ∧
      after.regs.get? .PC = some c.target ∧ after.regs.get? .x10 = some 0 ∧
      ∀ a, a < 2^64 → view.visible (BitVec.ofNat 64 a) = true →
        extractBytes (view.read after) a = memoryAfter bytes c.metadata.toNat c.records.toNat a

end Quic.RingTidy.RISCV64
