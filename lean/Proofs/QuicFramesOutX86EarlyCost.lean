import Proofs.QuicFramesOutX86Early
import Proofs.QuicFramesOutCost

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {α : Type}

theorem spaceRouteBound (charge : α → Nat) (a : Invocation os) (k : Later) :
    cost (spaceCharge charge) (spaceRoute α os.profile a.b k) ≤ 12 := by
  cases k <;> cases os <;> exact Nat.le_of_ble_eq_true rfl

theorem appRouteBound (charge : α → Nat) (a : Invocation os) :
    cost (spaceCharge charge) (appRoute α os.profile a.b) ≤ 17 := by
  rw [appRoute,costAppend,costAppend,costSteps,costSteps]
  have read : (appKeyLog os.profile a.b).length = 3 := rfl
  have test : (appAvailLog a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have := spaceRouteBound charge a .application
  omega

theorem hsRouteBound (charge : α → Nat) (a : Invocation os) :
    cost (spaceCharge charge) (hsRoute α os.profile a.b) ≤ 19 := by
  have read : (hsKeyLog os.profile a.b).length = 3 := rfl
  have test : (hsAvailLog a.b).length = 2 := rfl
  have drop : (hsDiscardLog a.b).length = 2 := rfl
  have := spaceRouteBound charge a .handshake
  unfold hsRoute
  split <;> simp only [costAppend,costSteps] <;> omega

theorem finalRouteBound (charge : α → Nat) (a : Invocation os) :
    cost (spaceCharge charge) (finalRoute α os.profile a.b) ≤ 40 := by
  have app := appRouteBound charge a
  have hs := hsRouteBound charge a
  have f : (final2Log a.b).length = 2 := rfl
  have g : (final1Log a.b).length = 2 := rfl
  unfold finalRoute
  split
  · rw [costSteps];omega
  · split
    · simp only [costAppend,costSteps];omega
    · split <;> simp only [costAppend,costSteps] <;> omega

theorem earlyBound (charge : α → Nat) (a : Invocation os) :
    cost (spaceCharge charge) (earlyTrace α a) ≤ 136 := by
  have outside := outsideCost a
  have tests := finalRouteBound charge a
  have phase : (phaseLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have guard : (closeGuardLog a.b).length ≤ 8 := by
    unfold closeGuardLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have flavor : (flavorLog a.b).length ≤ 5 := by
    unfold flavorLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have write : (fallbackLog a.b 0).length ≤ 8 := Nat.le_of_ble_eq_true rfl
  have clear : (clearTrace a.b).length ≤ 4 := by
    unfold clearTrace
    split <;> exact Nat.le_of_ble_eq_true rfl
  simp only [earlyTrace,afterEmission,costAppend,costSteps,closePrefix,phaseTrace,
    choiceLog,List.length_append]
  omega

end Quic.FramesOut.X86_64
