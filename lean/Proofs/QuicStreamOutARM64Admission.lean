import Proofs.QuicStreamOutAdmission
import Proofs.QuicStreamOutARM64ControlGuard
import Proofs.QuicStreamOutARM64GateCheck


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


variable {n : Nat} {gate : MayElicit.Input}

variable {ring : Load os.profile} {m : Bytes}

def actionPC (c : Control) : Action → Nat
  | .gate => emitAt c
  | other => guardExit c other

def admissionLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) (c : Control) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  ((gateSetupLog p b c).map Observation.step ++
    ([callEvent b (gateCall c)].map Observation.step ++
      [.nested .admission (.inl (MayElicit.Contract.planned p (gateKey p b ring c)))])) ++
    (resultLog p b c).map Observation.step

theorem admissionCost {α : Type} (charge : α → Nat) (b : Buffers) (c : Control)
    (len : (MayElicit.Contract.planned os.profile (gateKey os.profile b ring c)).length =
      MayElicit.Resources.steps os.profile) :
    cost (gateCharge charge) (admissionLog α os.profile b ring c) ≤ 60 := by
  rw [admissionLog,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costGate,len]
  cases os <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

def selectLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) (c : Control)
    (flags : UInt64) (n : Nat) : List (Observation (Sum MayElicit.Contract.Observations α)) :=
  (guardLog b flags c).map Observation.step ++
    if c.check flags (b.q.room-n) = .gate then admissionLog α p b ring c else []

theorem selectControl (e : Loaded l a) (z : GateImage a ring) (rest : Children Arm64.State)
    (c : Control) (h : Active a s (guardEntry c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (values : GateValues a.b m gate)
    {flags : UInt64} (data : guardWord a.b s = flags.toBitVec) (fit : n ≤ a.b.q.room) :
    let log := selectLog rest.Log os.profile a.b ring c flags n
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest) log s t ∧
      Active a t (actionPC c (c.action flags (a.b.q.room-n) gate)) n ∧
      Installed os.profile a.b m (bytes t.mem) (controlSlots a) ∧
      ∀ charge, cost (gateCharge charge) log ≤ 70 := by
  obtain ⟨u,first,same,next⟩ := checkControl e c h data fit
  have start : Route engine os.profile a.b (gateChildren a ring rest)
      ((guardLog a.b flags c).map Observation.step) s u :=
    .block first (guardScope e flags c)
  have kept : Installed os.profile a.b m (bytes u.mem) (controlSlots a) := by
    rw [same];exact bank
  have bound := guardLength a.b flags c
  dsimp only
  rw [selectLog,Control.action]
  by_cases go : c.check flags (a.b.q.room-n) = .gate
  · rw [if_pos go,go]
    rw [go] at next
    let ctx : GateContext := ⟨c,gate,m,n⟩
    obtain ⟨v,ran,after,len⟩ := throughGate e z rest ctx next kept values
    obtain ⟨t,done,unchanged,active⟩ := checkGate e ctx after
    refine ⟨t,start.append (ran.append (.block done (resultScope e c))),?_,?_,?_⟩
    · change Active a t (if permits gate then emitAt c else guardExit c .skip) n at active
      change Active a t (actionPC c (if permits gate then .gate else .skip)) n
      cases eq : permits gate <;> rw [eq] at active <;> exact active
    · rw [unchanged];exact after.bank
    · intro charge
      rw [costAppend,costSteps]
      exact Nat.add_le_add bound (admissionCost (ring := ring) (os := os) charge a.b c len)
  · rw [if_neg go,List.append_nil]
    refine ⟨u,start,?_,kept,?_⟩
    · cases state : c.check flags (a.b.q.room-n) <;> rw [state] at next <;>
        first | exact next | contradiction
    · intro charge
      rw [costSteps];omega

end Quic.StreamOut.ARM64
