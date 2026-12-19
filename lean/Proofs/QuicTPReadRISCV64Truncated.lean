import Proofs.QuicTPReadRISCV64Reject
import Proofs.QuicTPReadTruncatedID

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

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def truncatedLog (α : Type) (b : Buffers) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (.step ⟨b.entry,fetchWidth b.entry 0,[]⟩ :: (initLog b).map Observation.step) ++
    tagLog α b b.start wire ++ (rejectLog b).map Observation.step ++
    (.step (errorEvent b) :: (restoreLog b).map Observation.step)

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem truncatedRun (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (bad : TruncatedID (incomingWire a.b (bytes a a.initial))) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (truncatedLog rest.Log a.b (incomingWire a.b (bytes a a.initial))) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
        (incomingWire a.b (bytes a a.initial)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (truncatedLog rest.Log a.b (incomingWire a.b (bytes a a.initial))) ≤ 184 := by
  let c := decodedChildren a rest
  obtain ⟨s0,r0,h0⟩ := loopStart e c
  obtain ⟨s1,r1,h1,status,_,bound⟩ := readTag e z rest h0 bad.1
  obtain ⟨status2,invalid⟩ := badTag bad.2
  rw [status2] at status
  obtain ⟨s2,r2,h2⟩ := rejectTag e c h1 status
  obtain ⟨t,r3,abi,code,kept,eq⟩ := failure e c h2
  have run : Route engine .linuxRV a.b c
        (truncatedLog rest.Log a.b (incomingWire a.b (bytes a a.initial))) a.initial t :=
    .append (.append (.append r0 r1) r2) r3
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,run,first,unique,abi,code,kept,rejectOutcome bad.1 invalid eq,?_⟩
  intro charge
  rw [truncatedLog,costAppend,costAppend,costAppend,costSteps,stepCons,stepCons]
  have firstCost : 1 + (initLog a.b).length +
      (rejectLog a.b).length + (1 + (restoreLog a.b).length) = 52 := rfl
  have := bound charge
  omega

theorem truncatedTrace {d : Invocation} {k : Load .linuxRV}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (bad : TruncatedID (incomingWire a.b (bytes a a.initial))) (rest : Children RAMMachine) :
    ∃ log t u, Route engine .linuxRV a.b (decodedChildren a rest) log a.initial t ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log d.initial u ∧
      HasWord t 10 8 ∧ HasWord u 10 8 := by
  obtain ⟨t,r,_,_,_,status,_⟩ := truncatedRun e z rest bad
  obtain ⟨u,r',_,_,_,status',_⟩ := truncatedRun f w rest (bad.transfer pub)
  refine ⟨_,t,u,r,?_,status,status'⟩
  have same : truncatedLog rest.Log a.b (incomingWire a.b (bytes a a.initial)) =
      truncatedLog rest.Log d.b (incomingWire d.b (bytes d d.initial)) := by
    rw [truncatedLog,truncatedLog,tagLog_public rest.Log a.b a.b.start _ _ pub.size (tag_args pub).2,layoutEq]
  rw [same]
  exact r'

end Quic.TPRead.RISCV64
