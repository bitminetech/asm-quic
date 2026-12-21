import Proofs.QuicOnAckRISCV64PrepareSample
import Proofs.QuicOnAckRISCV64SampleStop
import Proofs.QuicOnAckSampleLink
import Proofs.QuicOnAckRISCV64Launch

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address} {q : Request}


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

structure AtSample (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (v w : Address)
    (s : RAMMachine) : Prop extends Launched a m (sampleSlots .linuxRV v w slots) .sample s where
  args : SampleRegs a s

theorem enterSample (e : Loaded l a) (z : SampleImage a) (h : Active l a q s (callOffset .sample))
    (bank : Installed .linuxRV a.b m (bytes a s) (sampleSlots .linuxRV v w slots))
    (args : SampleRegs a s) :
    let t := callStep l.actualEntry (callOffset .sample) (a.b.child Call.sample.kind) s
    Path engine .linuxRV a.b [callEvent a.b .sample] s t ∧ AtSample a m slots v w t := by
  intro t
  have can : (a.b.child Call.sample.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .sample e h bank can
  exact ⟨start.1,start.2,⟨args.conn.callKeep (by decide),args.latest.callKeep (by decide),args.delay.callKeep (by decide),args.now.callKeep (by decide)⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtSample.linked (h : AtSample a m slots v w s) (e : Loaded l a) :
    RTTSample.Registered.LinkedCall .linuxRV (a.calls (Call.sample.index .linuxRV)) (mappedRead a.physical s) a.b.connection := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  exact sampleLinked e.geometry e.incoming.1 e.located e.link im

end Quic.OnAck.RISCV64
