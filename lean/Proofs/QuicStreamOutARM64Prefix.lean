import Proofs.QuicStreamOutARM64Controls

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}

abbrev IndexedLog (α : Type) := Sum (List StreamIndex.Registered.TraceEvent) α

def injectIndex {α : Type} (x : IndexedLog α) : ControlLog (IndexedLog α) :=
  .inr (.inr (.inr (.inr x)))

def prefixCharge {α : Type} (charge : α → Nat) : ControlLog (IndexedLog α) → Nat :=
  controlCharge (Sum.elim List.length charge)

def openingLog (α : Type) (p : Profile) (b : Buffers) : List (Observation (ControlLog (IndexedLog α))) :=
  let head : List Event :=
    firstEvent b :: (indexPrefix p b ++ [callEvent b .lookup])
  (head.map Observation.step ++ [.nested .index (injectIndex (.inl (lookupTrace b)))]) ++
    (primeLog p b).map Observation.step

theorem openingCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) :
    cost (prefixCharge charge) (openingLog α p b) ≤ 64 := by
  simp only [openingLog,costAppend,costSteps,indexPrefix,List.length_cons,List.length_append,List.length_nil]
  exact Nat.le_of_ble_eq_true rfl

theorem openScheduler (e : Loaded l a) (img : IndexImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring (indexChild a rest))
        (openingLog rest.Log os.profile a.b) a.initial t ∧
      Scheduled a t (guardEntry .reset) (startState a.b (bytes a.initial.mem)) ∧
      StreamIndex.Registered.Footprint os.profile (lookupKey a.b) := by
  obtain ⟨t,head,h,safe⟩ := startControls e img rest
  have only : OnlyCalls (fun k => k = .index) (indexAndPrime a rest) := by
    refine OnlyCalls.append (OnlyCalls.append (OnlyCalls.steps _ _) ?_) (OnlyCalls.steps _ _)
    intro k x mem
    exact (Observation.nested.inj (List.mem_singleton.mp mem)).1
  have lifted := head.liftCalls (d := controlChildren a ring (indexChild a rest))
    (injectIndex (α := rest.Log)) only
    (by intro k eq;subst k;intros;rfl)
    (by intro k eq;subst k;intros;assumption)
  simp only [indexAndPrime,indexedLog,List.map_append,relabelSteps] at lifted
  have view := ControlView.start (orig := bytes a.initial.mem) e.geometry e.fields
    (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
  exact ⟨t,lifted,⟨h.active,_,h.bank,view⟩,safe⟩

noncomputable def prefixLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (ring : Load p) :=
  openingLog α p b ++ controlsLog (IndexedLog α) p b calls ring (startState b (fun _ => 0))

theorem throughControls (e : Loaded l a) (img : IndexImage a) (z : GateImage a ring)
    (put : PutImage a) (recImage : RecordImage a) (mark : MarkImage a) (rest : Children Arm64.State) :
    let log := prefixLog rest.Log os.profile a.b a.calls ring
    ∃ t, Route engine os.profile a.b (controlChildren a ring (indexChild a rest)) log a.initial t ∧
      Scheduled a t (guardExit .credit .skip) (controls a.b.q (startState a.b (bytes a.initial.mem))) ∧
      StreamIndex.Registered.Footprint os.profile (lookupKey a.b) ∧
      ∀ charge, cost (prefixCharge charge) log ≤ 1459 := by
  intro log
  obtain ⟨v,head,ready,safe⟩ := openScheduler e img ring rest
  obtain ⟨t,run,done,bound⟩ := runControls e z put recImage mark (indexChild a rest) ready
  have agree := controlsPublic (IndexedLog rest.Log) os.profile a.b a.calls ring
    (ControlPublic.start a.b (bytes a.initial.mem) (fun _ => 0))
  unfold log prefixLog
  rw [← agree]
  refine ⟨t,.append head run,done,safe,?_⟩
  intro charge
  rw [costAppend]
  exact Nat.add_le_add (openingCost charge os.profile a.b) (bound (Sum.elim List.length charge))

end Quic.StreamOut.ARM64
