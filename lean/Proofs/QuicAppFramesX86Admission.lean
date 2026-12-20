import Proofs.QuicAppFramesAdmission
import Proofs.QuicAppFramesX86ControlGuard
import Proofs.QuicAppFramesX86GateCheck


namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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


variable {n : Nat} {gate : MayElicit.Input}

variable {ring : Load os.profile} {m : Bytes}

def admissionLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) (c : Control) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  ((gateSetupLog p b c).map Observation.step ++
    ([callEvent p b (gateCall c)].map Observation.step ++
      [.nested .admission (.inl (MayElicit.Contract.planned p (gateKey p b ring c)))])) ++
    (resultLog p b c).map Observation.step

theorem admissionCost {α : Type} (charge : α → Nat) (b : Buffers) (c : Control)
    (len : (MayElicit.Contract.planned os.profile (gateKey os.profile b ring c)).length =
      MayElicit.Resources.steps os.profile) :
    cost (gateCharge charge) (admissionLog α os.profile b ring c) ≤ 60 := by
  rw [admissionLog,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costGate,len]
  cases os <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

def selectLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) (c : Control)
    (flags : UInt64) (pending : Bool) (n : Nat) : List (Observation (Sum MayElicit.Contract.Observations α)) :=
  (guardLog p b flags pending c).map Observation.step ++
    if c.check flags pending (b.q.room-n) then admissionLog α p b ring c else []

theorem selectControl (e : Loaded l a) (z : GateImage a ring) (rest : Children Cpu)
    (c : Control) (h : Active a s (guardEntry c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (values : GateValues a.b m gate)
    {flags : UInt64} {pending : Bool}
    (bits : Quic.StreamFree.Registered.wordAt m (a.b.connection+72) = flags.toBitVec)
    (sequence : Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = retireWord a.b.q pending)
    (fit : n ≤ a.b.q.room) :
    let log := selectLog rest.Log os.profile a.b ring c flags pending n
    let go := c.action flags pending (a.b.q.room-n) gate
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest) log s t ∧
      Active a t (if go then emitAt c else controlEnd c) n ∧
      (if go then Prepared a m t c else Installed os.profile a.b m (bytes t.mem) (controlSlots a)) ∧
      ∀ charge, cost (gateCharge charge) log ≤ 70 := by
  have data : guardWord a.b s = flags.toBitVec := by
    have valid : (a.b.connection+72).toNat+8 ≤ 2^64 :=
      subvalid e.geometry.state (flagRange e.geometry).1
    unfold guardWord
    rw [Quic.TPWrite.X86_64.read_word _ _ valid]
    exact (bank.connectionWord e.geometry (d := 72) (by decide)).trans bits
  have word : s.mem.readSize .q (a.b.connection+224) = retireWord a.b.q pending := by
    have valid : (a.b.connection+224).toNat+8 ≤ 2^64 :=
      subvalid e.geometry.state (e.geometry.connectionRead (i := 224) (by decide))
    rw [Quic.TPWrite.X86_64.read_word _ _ valid]
    exact (bank.connectionWord e.geometry (d := 224) (by decide)).trans sequence
  obtain ⟨u,first,next,kept⟩ := checkControl e c h bank data word fit
  have start : Route engine os.profile a.b (gateChildren a ring rest)
      ((guardLog os.profile a.b flags pending c).map Observation.step) s u :=
    .block first (guardScope e flags pending c)
  have bound := guardLength os.profile a.b flags pending c
  dsimp only
  rw [selectLog,Control.action]
  cases go : c.check flags pending (a.b.q.room-n) <;> rw [go] at next kept
  · simp only [Bool.false_eq_true,if_false,Bool.false_and,List.append_nil] at next kept ⊢
    refine ⟨u,start,next,kept,?_⟩
    intro charge
    rw [costSteps]
    omega
  · simp only [if_true,Bool.true_and] at next kept ⊢
    let ctx : GateContext := ⟨c,gate,m,n⟩
    obtain ⟨v,ran,after,len⟩ := throughGate e z rest ctx next kept values
    obtain ⟨t,done,unchanged,active⟩ := checkGate e ctx after
    refine ⟨t,start.append (ran.append (.block done (resultScope e c))),active,?_,?_⟩
    · have held := after.bank
      rw [← unchanged] at held
      split
      · exact held
      · change Installed os.profile a.b m (bytes t.mem) (gateSlots a c) at held
        unfold gateSlots at held
        split at held
        · exact held.tail
        · exact held
    · intro charge
      rw [costAppend,costSteps]
      exact Nat.add_le_add bound (admissionCost (ring := ring) (os := os) charge a.b c len)

end Quic.AppFrames.X86_64
