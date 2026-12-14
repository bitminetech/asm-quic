import Expected.QuicSetLossTimerRFCRISCV64Schedule
import Requirements.QuicSetLossTimerRFC9002

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open Quic.PTOPeriod (Word Event)

def stackWords (sp : Word) : List Word :=
  [sp, sp + 8, sp + 16, sp + 24, sp + 32, sp + 40, sp + 48, sp + 56]

def ReadSlots (sp conn clock : Word) : List Word :=
  stackWords sp ++ clock :: readSlots conn

def WriteSlots (sp conn : Word) : List Word :=
  stackWords sp ++ [conn + lossTimerOffset]

def AccessFits (allowed : List Word) (access : Option (Word × Nat)) : Prop :=
  ∀ a, access = some a → a.2 = 8 ∧ a.1 ∈ allowed

def BoundedEvent (sp conn clock : Word) (event : Event) : Prop :=
  AccessFits (ReadSlots sp conn clock) event.2.1 ∧ AccessFits (WriteSlots sp conn) event.2.2

structure MemoryLease (sp conn clock : Word) where
  buffers : BufferLease conn clock
  stackRead : Word → Prop
  stackWrite : Word → Prop
  stackReadable : ∀ address ∈ stackWords sp, ∀ i < 8, stackRead (address + BitVec.ofNat 64 i)
  stackWritable : ∀ address ∈ stackWords sp, ∀ i < 8, stackWrite (address + BitVec.ofNat 64 i)

def AccessWithin (lease : MemoryLease sp conn clock) (event : Event) : Prop :=
  (∀ a, event.2.1 = some a → ∀ i < a.2,
    lease.stackRead (a.1 + BitVec.ofNat 64 i) ∨ lease.buffers.readable (a.1 + BitVec.ofNat 64 i)) ∧
  (∀ a, event.2.2 = some a → ∀ i < a.2,
    lease.stackWrite (a.1 + BitVec.ofNat 64 i) ∨ lease.buffers.exclusivelyWritable (a.1 + BitVec.ofNat 64 i))

def TimerAccessExpected : Prop :=
  ∀ base sp conn clock i events, TimerSchedule base sp conn clock i events →
    ∀ event ∈ events, BoundedEvent sp conn clock event ∧
      ∀ lease : MemoryLease sp conn clock, AccessWithin lease event

end Quic.SetLossTimer.RFC9002.RISCV64
