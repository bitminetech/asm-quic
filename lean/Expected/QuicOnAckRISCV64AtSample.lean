import Expected.QuicOnAckMarked
import Expected.QuicOnAckRISCV64SampleStop
import Expected.QuicOnAckRISCV64SentTrace
import Expected.QuicOnAckSampleLink
import Expected.QuicOnAckSentStorage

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
def sampleText (b : Buffers) : Region := ⟨b.child .rtt,182⟩

def sampleCall (a : Invocation) (s : RAMMachine) : RTTSample.RISCV64.Call :=
  ⟨s,a.b.child .rtt,a.b.connection,latestPtr .linuxRV a.b,delayPtr .linuxRV a.b,a.b.clock,
    childSP .linuxRV a.b,resume a.b .sample⟩

structure SampleImage (a : Invocation) where
  valid : (Region.mk (a.b.child .rtt) 184).Valid
  aligned : (a.b.child .rtt).toNat % 4 = 0
  fixed : ∀ v, (Region.mk (a.b.child .rtt) 184).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (sampleText a.b).Contains v → a.executable v
  padding : ∀ s, PlatformFrame a s →
    mappedBytes (mapping a s) (a.b.child .rtt + 182) 2 = 0x13
  footprint : Nat → Prop
  protect : ∀ v, RTTSample.RISCV64.ReadOnlyAddress (sampleCall a a.initial) v →
    ∀ i, i < 8 → footprint (a.physical v + BitVec.ofNat 64 i).toNat
  reserve : ∀ d, RTTSample.RISCV64.WriteOffset d →
    ∀ i, i < 8 → ¬ footprint (a.physical (a.b.connection+d) + BitVec.ofNat 64 i).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ i ∈ RTTSample.RISCV64.offsets,
    InitialFetchGranules (mapping a s) t (a.b.child .rtt + BitVec.ofNat 64 i)
      (RTTSample.RISCV64.halfword i) (RTTSample.RISCV64.highHalf (mapping a s) (a.b.child .rtt) i)
  load : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ v, RTTSample.RISCV64.ReadAddress (sampleCall a s) v →
    RTTSample.RISCV64.WordUnchanged s t (a.physical v) →
    RTTSample.RISCV64.LoadGrant (mapping a s) t v (a.physical v)
  store : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ d, RTTSample.RISCV64.WriteOffset d →
    OrdinaryWordWrite t (a.b.connection+d) (a.physical (a.b.connection+d))

end Quic.OnAck.RISCV64
