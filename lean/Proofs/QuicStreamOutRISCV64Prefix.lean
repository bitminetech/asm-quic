import Proofs.QuicStreamOutRISCV64Controls

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}

abbrev IndexedLog (α : Type) := Sum (List StreamIndex.Registered.TraceEvent) α

def injectIndex {α : Type} (x : IndexedLog α) : ControlLog (IndexedLog α) :=
  .inr (.inr (.inr (.inr x)))

def prefixCharge {α : Type} (charge : α → Nat) : ControlLog (IndexedLog α) → Nat :=
  controlCharge (Sum.elim List.length charge)

def openingLog (α : Type) (b : Buffers) : List (Observation (ControlLog (IndexedLog α))) :=
  let head : List Event :=
    ⟨b.entry,fetchWidth b.entry 0,[]⟩ :: (indexPrefix b ++ [callEvent b .lookup])
  (head.map Observation.step ++ [.nested .index (injectIndex (.inl (lookupTrace b)))]) ++
    (primeLog b).map Observation.step

theorem openingCost {α : Type} (charge : α → Nat) (b : Buffers) :
    cost (prefixCharge charge) (openingLog α b) ≤ 64 := by
  simp only [openingLog,costAppend,costSteps,indexPrefix,List.length_cons,List.length_append,List.length_nil]
  exact Nat.le_of_ble_eq_true rfl

theorem openScheduler (e : Loaded l a) (img : IndexImage a) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring (indexChild a rest))
        (openingLog rest.Log a.b) a.initial t ∧
      Scheduled l a t (guardEntry .reset) (startState a.b (bytes a a.initial)) ∧
      StreamIndex.Registered.Footprint .linuxRV (lookupKey a.b) := by
  obtain ⟨t,head,h,safe⟩ := startControls e img rest
  have only : OnlyCalls (fun k => k = .index) (indexAndPrime a rest) := by
    refine OnlyCalls.append (OnlyCalls.append (OnlyCalls.steps _ _) ?_) (OnlyCalls.steps _ _)
    intro k x mem
    exact (Observation.nested.inj (List.mem_singleton.mp mem)).1
  have lifted := head.liftCalls (d := controlChildren a put ring (indexChild a rest))
    (injectIndex (α := rest.Log)) only
    (by intro k eq;subst k;intros;rfl)
    (by intro k eq;subst k;intros;assumption)
  simp only [indexAndPrime,indexedLog,List.map_append,relabelSteps] at lifted
  have view := ControlView.start (orig := bytes a a.initial) e.geometry e.fields
    (fun _ ok => mappedWord ok rfl)
  exact ⟨t,lifted,⟨h.active,_,h.bank,view⟩,safe⟩

noncomputable def prefixLog (α : Type) (b : Buffers) (calls : Calls .linuxRV) (ring : Load .linuxRV) :=
  openingLog α b ++ controlsLog (IndexedLog α) b calls ring (startState b (fun _ => 0))

theorem throughControls (e : Loaded l a) (img : IndexImage a) (z : GateImage a ring)
    (put : PutImage a) (recImage : RecordImage a) (mark : MarkImage a) (rest : Children RAMMachine) :
    let log := prefixLog rest.Log a.b a.calls ring
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring (indexChild a rest)) log a.initial t ∧
      Scheduled l a t (guardExit .credit .skip) (controls a.b.q (startState a.b (bytes a a.initial))) ∧
      StreamIndex.Registered.Footprint .linuxRV (lookupKey a.b) ∧
      ∀ charge, cost (prefixCharge charge) log ≤ 1459 := by
  intro log
  obtain ⟨v,head,ready,safe⟩ := openScheduler e img put ring rest
  obtain ⟨t,run,done,bound⟩ := runControls e z put recImage mark (indexChild a rest) ready
  have agree := controlsPublic (IndexedLog rest.Log) a.b a.calls ring
    (ControlPublic.start a.b (bytes a a.initial) (fun _ => 0))
  unfold log prefixLog
  rw [← agree]
  refine ⟨t,.append head run,done,safe,?_⟩
  intro charge
  rw [costAppend]
  exact Nat.add_le_add (openingCost charge a.b) (bound (Sum.elim List.length charge))

end Quic.StreamOut.RISCV64
