import Proofs.QuicPacketBuildCost
import Proofs.QuicPacketBuildRISCV64Length

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)


abbrev FrontLog (α : Type) := Sum SpaceLog (Sum ZeroLog (Sum PutLog α))

def frontChildren (a : Invocation) (z : PutImage a) (rest : Children RAMMachine) :=
  spaceChildren a (zeroChildren a (varintChildren a z rest))

def frontCharge {α : Type} (charge : α → Nat) : FrontLog α → Nat :=
  spaceCharge (zeroCharge (varintCharge charge))

def putLabel {α : Type} (x : Sum PutLog α) : FrontLog α := .inr (.inr x)

theorem frontPut (e : Loaded l a) (z : PutImage a) (rest : Children RAMMachine)
    (c : SavedToken l a s) :
    ∃ t, Route engine .linuxRV a.b (frontChildren a z rest)
      ((encodeLog rest.Log a).map (relabel putLabel)) s t ∧ SizeReady l a t := by
  obtain ⟨t,run,res⟩ := encodeToken e z rest c
  refine ⟨t,run.liftCalls (d := (frontChildren a z rest)) putLabel (permit := fun k => k = .varint)
    ?_ (by rintro k rfl _ _;rfl) (by rintro k rfl _ _ _ h;exact h),res⟩
  refine (OnlyCalls.steps _ _).append ?_
  intro k x mem
  rcases List.mem_cons.mp mem with bad | tail
  · cases bad
  · have eq := List.mem_singleton.mp tail
    cases eq
    rfl

noncomputable def initialRoute (α : Type) (a : Invocation) : List (Observation (FrontLog α)) :=
  ((roleLog a.b).map Observation.step ++ (budgetLog a.b).map Observation.step) ++
  if retryBudget a.b < retryCount a.b then [] else
    ((((saveTokenLog a.b).map Observation.step ++
      (encodeLog α a).map (relabel putLabel)) ++
      (sizeLog a.b).map Observation.step) ++
      (tokenCopyLog a.b).map Observation.step) ++
      (lengthLog a.b).map Observation.step

theorem initialCost {α : Type} (charge : α → Nat) (a : Invocation) :
    cost (frontCharge charge) (initialRoute α a) ≤ 8350 := by
  have enc : cost (frontCharge charge) ((encodeLog α a).map (relabel putLabel)) ≤ 80 := by
    rw [encodeLog,List.map_append,relabelSteps,costAppend,costSteps]
    exact Nat.le_of_ble_eq_true rfl
  have := sizeCost a.b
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

theorem throughInitial (e : Loaded l a) (z : PutImage a) (rest : Children RAMMachine)
    (c : Positioned l a s 200) :
    ∃ t, Route engine .linuxRV a.b (frontChildren a z rest) (initialRoute rest.Log a) s t ∧
      (if retryBudget a.b < retryCount a.b then Positioned l a t 486
       else NumberReady l a t (initialBytes a.b (bytes a a.initial)) 2) := by
  obtain ⟨u,role,here,num⟩ := rolePath e c
  obtain ⟨v,limit,pos,count,dst⟩ := budgetPath e here num
  have first : Route engine .linuxRV a.b (frontChildren a z rest)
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

end Quic.PacketBuild.RISCV64
