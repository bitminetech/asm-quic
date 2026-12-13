import Proofs.QuicRecvPNRISCV64Scope
import Proofs.QuicRecvPNRISCV64Run

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

def writeSlots (g : Guest) : Update → Nat
  | .insert _ => min ((machineCount g).toNat + 1) 12
  | _ => (machineCount g).toNat

theorem insertTailScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i k fuel : Nat}
    (sized : i + fuel = k) (cursor : k ≤ insertCursor g) :
    Scope l g true true (writeSlots g (.insert i)) (insertionTailEvents l g i k fuel) := by
  have relation : insertCursor g + 1 = min ((machineCount g).toNat + 1) 12 := by
    unfold insertCursor
    omega
  have kBound : k < writeSlots g (.insert i) := by change k < min ((machineCount g).toNat + 1) 12; rw [← relation]; omega
  have nBound : writeSlots g (.insert i) ≤ 12 := Nat.min_le_right _ _
  have active (n : Nat) (h : n < k) : n < (machineCount g).toNat := by unfold insertCursor at cursor; omega
  induction fuel generalizing k with
  | zero =>
    subst k
    unfold insertionTailEvents insertExitEvents countExitEvents leafReturnEvents
    dsimp only [List.cons_append,List.nil_append,Image.base]
    scope_vector
  | succ fuel ih =>
    have stepCount : k - 1 < (machineCount g).toNat := active (k - 1) (by omega)
    have move : Scope l g true true (writeSlots g (.insert i)) (insertMoveEvents l g k) := by
      unfold insertMoveEvents copyEvents
      dsimp only [List.cons_append,List.nil_append,Image.base]
      scope_vector
    unfold insertionTailEvents
    refine scopeAppend (scopeAppend ?_ move) (ih (by omega) (by omega) (by omega) ?_)
    · scope_vector
    · intro n h
      exact active n (by omega)

theorem insertScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} (legal : (machineCount g).toNat ≤ 12) (active : i ≤ (machineCount g).toNat) :
    Scope l g true true (writeSlots g (.insert i)) (insertBodyEvents l g i) := by
  unfold insertBodyEvents insertRunEvents
  refine scopeAppend (scopeAppend ?_ ?_) (scopeAppend (scopeAppend ?_ ?_) ?_)
  · unfold insertSetupEvents
    scope_vector
  · scope_vector
  · unfold insertEntryEvents
    scope_vector
  · unfold insertRouteEvents
    apply scopeAppend
    · scope_vector
    · split
      · unfold leafReturnEvents Image.base
        scope_vector
      · exact scopeEmpty _ _ _ _ _
  · split
    · exact scopeEmpty _ _ _ _ _
    · rename_i short
      refine scopeAppend (scopeAppend ?_ ?_) (insertTailScope loaded legal (by unfold insertCursor; omega) (Nat.le_refl _))
      · unfold insertCapacityEvents
        apply scopeAppend
        · scope_vector
        · split
          · exact scopeEmpty _ _ _ _ _
          · scope_vector
      · unfold insertSeedEvents
        scope_vector

theorem removeTailScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i fuel : Nat}
    (sized : i + fuel + 1 = (machineCount g).toNat) :
    Scope l g true true (machineCount g).toNat (removalTailEvents l g i fuel) := by
  induction fuel generalizing i with
  | zero =>
    unfold removalTailEvents removeGuardEvents removeExitEvents countExitEvents leafReturnEvents
    dsimp only [List.cons_append,List.nil_append,Image.base]
    scope_vector
  | succ fuel ih =>
    have move : Scope l g true true (machineCount g).toNat (removeMoveEvents l g i) := by
      unfold removeMoveEvents copyEvents
      dsimp only [List.cons_append,List.nil_append,Image.base]
      scope_vector
    unfold removalTailEvents
    refine scopeAppend (scopeAppend ?_ move) (ih (by omega))
    unfold removeGuardEvents
    scope_vector

theorem removeScope {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} (legal : (machineCount g).toNat ≤ 12) (active : i < (machineCount g).toNat) :
    Scope l g true true (machineCount g).toNat (removeRunEvents l g i) := by
  unfold removeRunEvents
  refine scopeAppend (scopeAppend ?_ ?_) ?_
  · unfold removeEntryEvents
    scope_vector
  · exact removeTailScope loaded legal (by omega)
  · scope_vector

end Quic.RecvPN.RISCV64
