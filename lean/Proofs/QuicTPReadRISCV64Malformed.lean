import Proofs.QuicTPReadRISCV64ShortSize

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

open EthLib.Networking.Quic (Varint)
variable {tail : Wire} {id : Varint}

def malformedLog {α : Type} (b : Buffers) (log : List (Observation α)) :
    List (Observation α) :=
  (.step ⟨b.entry,fetchWidth b.entry 0,[]⟩ :: (initLog b).map Observation.step) ++
    log ++
    (.step (errorEvent b) :: (restoreLog b).map Observation.step)

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem malformedRun (e : Loaded l a) (rest : Children RAMMachine)
    (budget : Nat) (log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)))
    (ne : (incomingWire a.b (bytes a a.initial)) ≠ []) (invalid : field (incomingWire a.b (bytes a a.initial)) = none)
    (body : ∀ s, LoopAt l a s 66 a.b.start (incomingWire a.b (bytes a a.initial)) {} →
      ∃ u, Route engine .linuxRV a.b (decodedChildren a rest) log s u ∧
        LoopAt l a u 1054 a.b.start (incomingWire a.b (bytes a a.initial)) {} ∧
        ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ budget) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (malformedLog a.b log) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
        (incomingWire a.b (bytes a a.initial)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (malformedLog a.b log) ≤ budget + 48 := by
  let c := decodedChildren a rest
  obtain ⟨s0,r0,h0⟩ := loopStart e c
  obtain ⟨s2,r2,h2,bound⟩ := body _ h0
  obtain ⟨t,r3,abi,code,kept,eq⟩ := failure e c h2
  have run : Route engine .linuxRV a.b c
        (malformedLog a.b log) a.initial t :=
    .append (.append r0 r2) r3
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,run,first,unique,abi,code,kept,rejectOutcome ne invalid eq,?_⟩
  intro charge
  rw [malformedLog,costAppend,costAppend,stepCons,stepCons]
  have firstCost : 1 + (initLog a.b).length +
      (1 + (restoreLog a.b).length) = 48 := rfl
  have := bound charge
  omega

theorem shortSizeRun (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (ok : (Varint.decodeList (incomingWire a.b (bytes a a.initial))).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (malformedLog a.b
          (shortSizeLog rest.Log a.b a.b.start (incomingWire a.b (bytes a a.initial)) tail)) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
        (incomingWire a.b (bytes a a.initial)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (malformedLog a.b
          (shortSizeLog rest.Log a.b a.b.start (incomingWire a.b (bytes a a.initial)) tail)) ≤ 329 := by
  obtain ⟨ne,invalid⟩ := invalid_size ok bad
  exact malformedRun e rest 281 _ ne invalid (fun _ h => shortSize e z rest h ok bad)

theorem shortSizeTrace {d : Invocation} {k : Load .linuxRV}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (ok : (Varint.decodeList (incomingWire a.b (bytes a a.initial))).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) (rest : Children RAMMachine) :
    ∃ log t u, Route engine .linuxRV a.b (decodedChildren a rest) log a.initial t ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log d.initial u ∧
      HasWord t 10 8 ∧ HasWord u 10 8 := by
  obtain ⟨ys,right,invalid,logs⟩ := shortSize_public rest.Log a.b a.b.start pub ok bad
  obtain ⟨t,r,_,_,_,status,_⟩ := shortSizeRun e z rest ok bad
  obtain ⟨u,r',_,_,_,status',_⟩ := shortSizeRun f w rest right invalid
  refine ⟨_,t,u,r,?_,status,status'⟩
  have same : malformedLog a.b
        (shortSizeLog rest.Log a.b a.b.start (incomingWire a.b (bytes a a.initial)) tail) =
      malformedLog d.b
        (shortSizeLog rest.Log d.b d.b.start (incomingWire d.b (bytes d d.initial)) ys) := by
    rw [logs,layoutEq]
  erw [same]
  exact r'

end Quic.TPRead.RISCV64
