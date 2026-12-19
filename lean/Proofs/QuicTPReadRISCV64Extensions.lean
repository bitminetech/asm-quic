import Proofs.QuicTPReadRISCV64Suffix
import Proofs.QuicTPReadExtensionFailure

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

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem malformedCost {α : Type} (charge : α → Nat) (b : Buffers) (log : List (Observation α)) :
    cost charge (malformedLog b log) ≤ cost charge log + 48 := by
  rw [malformedLog,costAppend,costAppend,stepCons,stepCons]
  have firstCost : 1 + (initLog b).length + (1 + (restoreLog b).length) = 48 := rfl
  omega

structure Rejected (a : Invocation) (rest : Children RAMMachine)
    (log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log))) (t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b (decodedChildren a rest) log a.initial t
  first : First engine .linuxRV a.b (decodedChildren a rest) a.initial t
  unique : ∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u
  abi : restores a t
  status : HasWord t 10 8
  kept : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a t v.toNat = bytes a a.initial v.toNat
  result : outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
    (incomingWire a.b (bytes a a.initial)) 8

theorem extensionRuns {xs : Wire} {d : Invocation} {k : Load .linuxRV}
    (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b) {ctx ctx' : Context}
    (pub : PublicWire ctx ctx' (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (ext : Extensions (incomingWire a.b (bytes a a.initial)) xs) (bad : field xs = none) :
    ∃ log t u, Rejected a rest log t ∧ Rejected d rest log u ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤
        148 * (incomingWire a.b (bytes a a.initial)).length + 336 := by
  let ca := decodedChildren a rest
  let cd := decodedChildren d rest
  obtain ⟨x,p₀,l₀⟩ := loopStart e ca
  obtain ⟨y,q₀,r₀⟩ := loopStart f cd
  have start : d.b.start = a.b.start := by rw [layout]
  rw [start] at r₀
  obtain ⟨log,u,v,ys,other,pub',p₁,q₁,l₁,r₁,bound⟩ :=
    skipMany e f z w rest layout ext pub l₀ r₀
  obtain ⟨suffix,u',v',p₂,q₂,l₂,r₂,limit⟩ :=
    rejectSuffix e f z w rest layout pub' bad l₁ r₁ (by intro _;simp)
  obtain ⟨t,p₃,abi,status,kept,eq⟩ := failure e ca l₂
  obtain ⟨t',q₃,abi',status',kept',eq'⟩ := failure f cd r₂
  have left : Route engine .linuxRV a.b ca (malformedLog a.b (log ++ suffix)) a.initial t :=
    (p₀.append (p₁.append p₂)).append p₃
  have right : Route engine .linuxRV d.b cd (malformedLog d.b (log ++ suffix)) d.initial t' :=
    (q₀.append (q₁.append q₂)).append q₃
  obtain ⟨first,unique⟩ := left.complete e.geometry.separate deterministic abi.1
  obtain ⟨first',unique'⟩ := right.complete f.geometry.separate deterministic abi'.1
  refine ⟨malformedLog a.b (log ++ suffix),t,t',
    ⟨left,first,unique,abi,status,kept,ext.rollback bad eq⟩,
    ⟨?_,first',unique',abi',status',kept',other.rollback (pub'.absent bad) eq'⟩,?_⟩
  · rw [layout];exact right
  · intro charge
    apply Nat.le_trans (malformedCost (decoderCharge charge) a.b (log ++ suffix))
    rw [costAppend]
    have := bound charge
    have := limit charge
    omega

end Quic.TPRead.RISCV64
