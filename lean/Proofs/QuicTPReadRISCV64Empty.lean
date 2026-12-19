import Proofs.QuicTPReadRISCV64Epilogue
import Proofs.QuicTPReadRISCV64Engine

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def failureLog (c : Children RAMMachine) (b : Buffers) : List (Observation c.Log) :=
  .step (errorEvent b) :: (restoreLog b).map Observation.step

theorem failure {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 1054 cur wire q) :
    ∃ t, Route engine .linuxRV a.b c (failureLog c a.b) s t ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      ∀ i < extent, view (bytes a t) a.b.connection i = view (bytes a a.initial) a.b.connection i := by
  obtain ⟨u,r,ready,code,mem⟩ := failStatus e h c
  obtain ⟨t,path,restores,status,same⟩ := epilogue e ready c code
  refine ⟨t,.append r path,restores,status,?_⟩
  rw [same,mem]
  exact ⟨h.mem.words.outside,h.mem.record e.geometry⟩

def emptyLog (c : Children RAMMachine) (b : Buffers) : List (Observation c.Log) :=
  (.step ⟨b.entry,fetchWidth b.entry 0,[]⟩ :: (initLog b).map Observation.step) ++
    (guardLog b).map Observation.step ++
    (initialLog b).map Observation.step ++ failureLog c b

theorem emptyRun (e : Loaded l a) (empty : a.b.start = a.b.stop) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c (emptyLog c a.b) a.initial t ∧
      First engine .linuxRV a.b c a.initial t ∧
      (∀ u, First engine .linuxRV a.b c a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
        (incomingWire a.b (bytes a a.initial)) 8 := by
  have wire : incomingWire a.b (bytes a a.initial) = [] := by
    simp [incomingWire,octets,Buffers.input,empty]
  obtain ⟨s0,r0,h0⟩ := loopStart e c
  rw [wire] at h0
  obtain ⟨s1,r1,h1⟩ := loopGuard e h0 c
  change LoopAt l a s1 876 a.b.start [] {} at h1
  obtain ⟨s2,r2,h2⟩ := initialGuard e h1 c
  change LoopAt l a s2 1054 a.b.start [] {} at h2
  obtain ⟨t,r3,abi,code,kept,eq⟩ := failure e c h2
  have run : Route engine .linuxRV a.b c (emptyLog c a.b) a.initial t :=
    .append (.append (.append r0 r1) r2) r3
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,run,first,unique,abi,code,kept,?_⟩
  rw [wire]
  exact ⟨rfl,eq⟩

theorem emptyTrace {d : Invocation} {k : Load .linuxRV}
    (e : Loaded l a) (f : Loaded k d) (empty : a.b.start = a.b.stop)
    (layoutEq : a.b = d.b) (c : Children RAMMachine) :
    ∃ log t u, Route engine .linuxRV a.b c log a.initial t ∧
      Route engine .linuxRV d.b c log d.initial u ∧
      HasWord t 10 8 ∧ HasWord u 10 8 := by
  obtain ⟨t,r,_,_,_,status,_⟩ := emptyRun e empty c
  obtain ⟨u,r',_,_,_,status',_⟩ := emptyRun f (by rw [← layoutEq];exact empty) c
  refine ⟨_,t,u,r,?_,status,status'⟩
  rw [layoutEq]
  exact r'

end Quic.TPRead.RISCV64
