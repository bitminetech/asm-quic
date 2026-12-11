import Expected.QuicSetLossTimerARM64Schedule

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (ptr)

def frameAreas (f : Word) : List Area :=
  [(f, 16), (f + 16, 16), (f + 32, 16), (f + 48, 8), (f + 56, 8), (f + 64, 8)]

def ReadAreas (f conn clock : Word) : List Area :=
  frameAreas f ++ (clock :: connectionReadSlots conn).map (fun p => (p, 8))

def WriteAreas (f conn : Word) : List Area :=
  frameAreas f ++ [(conn + lossTimerOffset, 8)]

def BoundedEvent (f conn clock : Word) (e : Event) : Prop :=
  (∀ a ∈ e.2.1, a ∈ ReadAreas f conn clock) ∧
    (∀ a ∈ e.2.2, a ∈ WriteAreas f conn)

structure MemoryLease (f conn clock : Word) where
  buffers : BufferLease conn clock
  stackRead : Word → Prop
  stackWrite : Word → Prop
  stackReadable : ∀ a ∈ frameAreas f, ∀ i < a.2, stackRead (a.1 + BitVec.ofNat 64 i)
  stackWritable : ∀ a ∈ frameAreas f, ∀ i < a.2, stackWrite (a.1 + BitVec.ofNat 64 i)

def AccessWithin (lease : MemoryLease f conn clock) (event : Event) : Prop :=
  (∀ a ∈ event.2.1, ∀ i < a.2,
    lease.stackRead (a.1 + BitVec.ofNat 64 i) ∨ lease.buffers.readable (a.1 + BitVec.ofNat 64 i)) ∧
  (∀ a ∈ event.2.2, ∀ i < a.2,
    lease.stackWrite (a.1 + BitVec.ofNat 64 i) ∨ lease.buffers.exclusivelyWritable (a.1 + BitVec.ofNat 64 i))

def TimerAccessExpected : Prop :=
  ∀ base s e, e ∈ beforeCommit base s ++ commitTail base s →
    BoundedEvent (frame s) (ptr s 0) (ptr s 1) e ∧
      ∀ lease : MemoryLease (frame s) (ptr s 0) (ptr s 1), AccessWithin lease e

def TimerPublicTraceExpected : Prop :=
  ∀ base s t, s.sp = t.sp → ptr s 0 = ptr t 0 → ptr s 1 = ptr t 1 →
    recovery s.mem.read64 (ptr s 0) (ptr s 1) = recovery t.mem.read64 (ptr t 0) (ptr t 1) →
    beforeCommit base s ++ commitTail base s = beforeCommit base t ++ commitTail base t

end Quic.SetLossTimer.ARM64
