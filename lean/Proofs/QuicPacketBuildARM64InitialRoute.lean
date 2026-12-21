import Proofs.QuicPacketBuildCost
import Proofs.QuicPacketBuildARM64Length

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)


abbrev FrontLog (α : Type) := Sum SpaceLog (Sum ZeroLog (Sum PutLog α))

def frontChildren (a : Invocation os) (rest : Children Arm64.State) :=
  spaceChildren a (zeroChildren a (varintChildren a rest))

def frontCharge {α : Type} (charge : α → Nat) : FrontLog α → Nat :=
  spaceCharge (zeroCharge (varintCharge charge))

def putLabel {α : Type} (x : Sum PutLog α) : FrontLog α := .inr (.inr x)

theorem frontPut (e : Loaded l a) (z : PutImage a) (rest : Children Arm64.State)
    (c : SavedToken a s) :
    ∃ t, Route engine os.profile a.b (frontChildren a rest)
      ((encodeLog rest.Log a).map (relabel putLabel)) s t ∧ SizeReady a t := by
  obtain ⟨t,run,res⟩ := encodeToken e z rest c
  refine ⟨t,run.liftCalls (d := (frontChildren a rest)) putLabel (permit := fun k => k = .varint)
    ?_ (by rintro k rfl _ _;rfl) (by rintro k rfl _ _ _ h;exact h),res⟩
  refine (OnlyCalls.steps _ _).append ?_
  intro k x mem
  rcases List.mem_cons.mp mem with bad | tail
  · cases bad
  · have eq := List.mem_singleton.mp tail
    cases eq
    rfl

noncomputable def initialRoute (α : Type) (a : Invocation os) : List (Observation (FrontLog α)) :=
  ((roleLog a.b).map Observation.step ++ (budgetLog a.b).map Observation.step) ++
  if retryBudget a.b < retryCount a.b then [] else
    ((((saveTokenLog a.b).map Observation.step ++
      (encodeLog α a).map (relabel putLabel)) ++
      (sizeLog os.profile a.b).map Observation.step) ++
      (tokenCopyLog a.b).map Observation.step) ++
      (lengthLog a.b).map Observation.step

theorem initialCost {α : Type} (charge : α → Nat) (a : Invocation os) :
    cost (frontCharge charge) (initialRoute α a) ≤ 8350 := by
  have enc : cost (frontCharge charge) ((encodeLog α a).map (relabel putLabel)) ≤ 80 := by
    rw [encodeLog,List.map_append,relabelSteps,costAppend,costSteps]
    exact Nat.le_of_ble_eq_true rfl
  have := sizeCost os.profile a.b
  have := roleCost a.b
  have : (budgetLog a.b).length ≤ 10 := Nat.le_of_ble_eq_true rfl
  have : (saveTokenLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have : (lengthLog a.b).length ≤ 8 := Nat.le_of_ble_eq_true rfl
  unfold initialRoute
  split
  · rw [List.append_nil,costAppend,costSteps,costSteps];omega
  · next ok =>
      have := tokenCopyCost a.b (Nat.le_of_not_lt ok)
      simp only [costAppend,costSteps]
      omega

theorem throughInitial (e : Loaded l a) (z : PutImage a) (rest : Children Arm64.State)
    (c : Positioned a s 220) :
    ∃ t, Route engine os.profile a.b (frontChildren a rest) (initialRoute rest.Log a) s t ∧
      (if retryBudget a.b < retryCount a.b then Positioned a t 532
       else NumberReady a t (initialBytes a.b (bytes a.initial.mem)) 2) := by
  obtain ⟨u,role,here,num⟩ := rolePath e c
  obtain ⟨v,limit,pos,count,dst⟩ := budgetPath e here num
  have first : Route engine os.profile a.b (frontChildren a rest)
      ((roleLog a.b).map Observation.step ++ (budgetLog a.b).map Observation.step) s v :=
    .append (.block role (roleScope e)) (.block limit (budgetScope e))
  unfold initialRoute
  by_cases large : retryBudget a.b < retryCount a.b
  · simp only [if_pos large,List.append_nil] at pos ⊢
    exact ⟨_,first,pos⟩
  simp only [if_neg large] at pos ⊢
  have ok := Nat.le_of_not_lt large
  obtain ⟨w,save,ready⟩ := saveToken e pos ok count dst
  obtain ⟨y,put,size⟩ := frontPut e z rest ready
  obtain ⟨i,run,sized⟩ := sizePath e size
  obtain ⟨j,move,cur⟩ := tokenCopy e sized ok
  obtain ⟨t,write,res⟩ := lengthPath e cur (e.geometry.initialFit _ ok)
  exact ⟨t,first.append (.append (.append (.append (.append (.block save (saveTokenScope e)) put)
    (.block run (sizeScope e))) (.block move (tokenCopyScope e ok))) (.block write (lengthScope e))),res⟩

end Quic.PacketBuild.ARM64
