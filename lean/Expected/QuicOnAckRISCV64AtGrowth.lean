import Expected.QuicOnAckRISCV64GrowthStop
import Expected.QuicOnAckRISCV64ThroughSample
import Expected.QuicOnAckTiming

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
def growthText (b : Buffers) : Region := ⟨b.child .growth,136⟩

def growthBody (a : Invocation) (s : RAMMachine) :=
  CCAckedRFC.RISCV64.continued s (a.b.child .growth)
    (mappedBytes (mapping a s) (underusedPtr .linuxRV a.b) 8)

def growthCall (a : Invocation) (s : RAMMachine) : CCAcked.RISCV64.Call :=
  ⟨growthBody a s,CCAckedRFC.RISCV64.bodyBase (a.b.child .growth),growthPtr a.b,
    sentPtr .linuxRV a.b,sizePtr .linuxRV a.b,childSP .linuxRV a.b,resume a.b .grow⟩

structure GrowthImage (a : Invocation) where
  valid : (growthText a.b).Valid
  aligned : (a.b.child .growth).toNat % 4 = 0
  fixed : ∀ v, (growthText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (growthText a.b).Contains v → a.executable v
  footprint : Nat → Prop
  reserve : ∀ i, i < 8 → ¬ footprint (a.physical (growthPtr a.b) + BitVec.ofNat 64 i).toNat
  gate : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ i ∈ CCAckedRFC.RISCV64.offsets,
    InitialFetchGranules (mapping a s) t (a.b.child .growth + BitVec.ofNat 64 i)
      (CCAckedRFC.RISCV64.halfword i) (CCAckedRFC.RISCV64.halfword (i+2))
  flag : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    CCAcked.RISCV64.WordUnchanged s t (a.physical (underusedPtr .linuxRV a.b)) →
    CCAcked.RISCV64.LoadGrant (mapping a s) t (underusedPtr .linuxRV a.b) (a.physical (underusedPtr .linuxRV a.b))
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint (growthBody a s) t →
    ∀ i ∈ CCAcked.RISCV64.offsets,
    InitialFetchGranules (mapping a s) t ((growthCall a s).base + BitVec.ofNat 64 i)
      (CCAcked.RISCV64.halfword i) (CCAcked.RISCV64.highHalf (mapping a s) (growthCall a s).base i)
  load : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint (growthBody a s) t →
    ∀ v, CCAcked.RISCV64.ReadAddress (growthCall a s) v →
    CCAcked.RISCV64.WordUnchanged (growthBody a s) t (a.physical v) →
    CCAcked.RISCV64.LoadGrant (mapping a s) t v (a.physical v)
  store : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint (growthBody a s) t →
    OrdinaryWordWrite t (growthPtr a.b) (a.physical (growthPtr a.b))

end Quic.OnAck.RISCV64
