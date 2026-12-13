import Proofs.QuicRecvPNRISCV64ScopeHelpers
import Proofs.QuicRecvPNRISCV64Public

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

theorem scopeFrames {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (publish mutate : Bool) (slots n : Nat) (bound : n ≤ 13) :
    Scope l g publish mutate slots (spillEvents l g n) ∧ Scope l g publish mutate slots (restoreEvents l g n) := by
  have spillSite (j : Nat) (hb : j < 13) : 2 + 2 * j ∈ Linked.recvRV.starts := by
    have options : j ∈ List.range 13 := List.mem_range.mpr hb
    exact of_decide_eq_true (List.all_eq_true.mp (by decide : (List.range 13).all
      (fun j => decide (2 + 2 * j ∈ Linked.recvRV.starts)) = true) j options)
  have restoreSite (j : Nat) (hb : j < 13) : 184 + 2 * j ∈ Linked.recvRV.starts := by
    have options : j ∈ List.range 13 := List.mem_range.mpr hb
    exact of_decide_eq_true (List.all_eq_true.mp (by decide : (List.range 13).all
      (fun j => decide (184 + 2 * j ∈ Linked.recvRV.starts)) = true) j options)
  constructor
  · intro e member
    obtain ⟨j, active, rfl⟩ := List.mem_map.mp member
    have h := List.mem_range.mp active
    exact ⟨fetchSite loaded .receiver _ _ (spillSite j (by omega)) (by decide) _ _,True.intro,
      writeLocal loaded _ _ _ _ (by omega)⟩
  · intro e member
    obtain ⟨j, active, rfl⟩ := List.mem_map.mp member
    have h := List.mem_range.mp active
    exact ⟨fetchSite loaded .receiver _ _ (restoreSite j (by omega)) (by decide) _ _,
      readLocal loaded _ (by omega),True.intro⟩

theorem walkScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (publish mutate : Bool) (slots : Nat)
    (legal : (machineCount g).toNat ≤ 12) (i fuel : Nat) (bound : i + fuel ≤ (machineCount g).toNat) :
    Scope l g publish mutate slots (walkEvents l g i fuel) := by
  induction fuel generalizing i with
  | zero =>
    unfold walkEvents
    scope_vector
  | succ fuel ih =>
    have active : i < (machineCount g).toNat := by omega
    unfold walkEvents
    refine scopeAppend (scopeAppend (scopeAppend ?_ ?_) ?_) ?_
    · scope_vector
    · unfold endpointEvents
      scope_vector
    · unfold classificationEvents
      apply scopeAppend
      · scope_vector
      · split
        · exact scopeEmpty _ _ _ _ _
        · apply scopeAppend
          · scope_vector
          · split
            · exact scopeEmpty _ _ _ _ _
            · scope_vector
    · split
      · apply scopeAppend
        · scope_vector
        · exact ih (i + 1) (by omega)
      · exact scopeEmpty _ _ _ _ _

theorem belowScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i : Nat} (active : i < (machineCount g).toNat) :
    Scope l g true true (machineCount g).toNat (belowEvents l g i) := by
  unfold belowEvents
  apply scopeAppend
  · unfold belowStartEvents
    scope_vector
  · split
    · rename_i next
      apply scopeAppend
      · unfold bridgeTestEvents
        scope_vector
      · split
        · refine scopeAppend (scopeAppend ?_ ?_) (removeScope loaded legal next)
          · unfold removeSetupEvents
            scope_vector
          · scope_vector
        · exact scopeEmpty _ _ _ _ _
    · exact scopeEmpty _ _ _ _ _

theorem actionScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) (i off : Nat)
    (origin : (off = 150 ∧ i = (machineCount g).toNat) ∨
      (off = 172 ∨ off = 132 ∨ off = 86) ∧ i < (machineCount g).toNat) :
    Scope l g true (!seenAction (actionAt g i off)) (writeSlots g (actionAt g i off)) (actionEvents l g i off) := by
  rcases origin with ⟨rfl,eq⟩ | ⟨rfl | rfl | rfl,active⟩
  · simp only [actionAt,actionEvents,show (150 : Nat) ≠ 172 by decide,show (150 : Nat) ≠ 132 by decide,
      show (150 : Nat) ≠ 86 by decide, if_neg, seenAction, Bool.not_false]
    apply scopeAppend
    · scope_vector
    · exact insertScope loaded legal (by omega)
  · exact scopeEmpty _ _ _ _ _
  · have above (slots : Nat) (bound : slots ≤ 12) (fits : i < slots) :
        Scope l g true true slots (aboveEvents l g i) := by
      unfold aboveEvents
      apply scopeAppend
      · scope_vector
      · split <;> scope_vector
    by_cases joined : aboveAdjacent g i
    · simp only [actionAt,actionEvents,show (132 : Nat) ≠ 172 by decide,if_neg,if_pos rfl,if_pos joined,
        seenAction,Bool.not_false,writeSlots,List.append_nil]
      exact above _ legal active
    · simp only [actionAt,actionEvents,show (132 : Nat) ≠ 172 by decide,if_neg,if_pos rfl,if_neg joined,seenAction,Bool.not_false]
      exact scopeAppend (above _ (Nat.min_le_right _ _) (by change i < min ((machineCount g).toNat + 1) 12; omega))
        (insertScope loaded legal (by omega))
  · by_cases joins : i + 1 < (machineCount g).toNat ∧ bridgeAdjacent g i
    · simpa only [actionAt,actionEvents,show (86 : Nat) ≠ 172 by decide,show (86 : Nat) ≠ 132 by decide,
        if_neg,if_pos rfl,if_pos joins,seenAction,Bool.not_false,writeSlots] using belowScope loaded legal active
    · simpa only [actionAt,actionEvents,show (86 : Nat) ≠ 172 by decide,show (86 : Nat) ≠ 132 by decide,
        if_neg,if_pos rfl,if_neg joins,seenAction,Bool.not_false,writeSlots] using belowScope loaded legal active

theorem receiverScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    Scope l g (legalCount g) (legalCount g && !seenAction (bodyAction g))
      (if legalCount g then writeSlots g (bodyAction g) else 0) (receiverEvents l g) := by
  obtain ⟨save, restore⟩ := scopeFrames loaded (legalCount g) (legalCount g && !seenAction (bodyAction g))
    (if legalCount g then writeSlots g (bodyAction g) else 0) 13 (by decide)
  unfold receiverEvents
  refine scopeAppend (scopeAppend (scopeAppend (scopeAppend (scopeAppend (scopeAppend (scopeAppend ?_ save) ?_) ?_) ?_) ?_) restore) ?_
  · have f := fetchSite loaded .receiver 0 2 (by decide) (by decide) none none
    intro e he
    have eq : e = event l.actualEntry 2 := List.mem_singleton.mp he
    subst e
    simpa only [Image.base, addr, BitVec.add_zero] using And.intro f (And.intro True.intro True.intro)
  · unfold setupEvents
    scope_vector
  · unfold overflowEvents
    apply scopeAppend
    · scope_vector
    · by_cases invalid : 12 < (machineCount g).toNat
      · rw [if_pos invalid]
        exact scopeEmpty _ _ _ _ _
      · rw [if_neg invalid]
        scope_vector
  · by_cases legal : (machineCount g).toNat ≤ 12
    · have yes : legalCount g = true := by simp [legalCount,legal]
      simp only [yes,if_true,Bool.true_and]
      have h := choiceBounds g 0 (machineCount g).toNat
      simp only [Nat.zero_add] at h
      have mid := actionScope loaded legal _ _ (h.imp id (fun x => ⟨x.1,x.2.2⟩))
      refine scopeAppend (scopeAppend (walkScope loaded _ _ _ legal _ _ (by omega)) mid) ?_
      unfold publishEvents
      split <;> scope_vector
    · have no : legalCount g = false := by simp [legalCount,legal]
      simp only [no,Bool.false_and,Bool.false_eq_true,if_false]
      exact scopeEmpty _ _ _ _ _
  · unfold statusEvents
    split <;> scope_vector
  · scope_vector

end Quic.RecvPN.RISCV64
