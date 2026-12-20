import Proofs.QuicAppFramesAdmission
import Proofs.QuicAppFramesRISCV64ControlGuard
import Proofs.QuicAppFramesRISCV64GateCheck


noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


variable {n : Nat} {gate : MayElicit.Input}

variable {ring : Load .linuxRV} {m : Bytes}

def admissionLog (α : Type) (b : Buffers) (ring : Load .linuxRV) (c : Control) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  ((gateSetupLog b c).map Observation.step ++
    ([callEvent b (gateCall c)].map Observation.step ++
      [.nested .admission (.inl (MayElicit.Contract.planned .linuxRV (gateKey .linuxRV b ring c)))])) ++
    (resultLog b c).map Observation.step

theorem admissionCost {α : Type} (charge : α → Nat) (b : Buffers) (c : Control)
    (len : (MayElicit.Contract.planned .linuxRV (gateKey .linuxRV b ring c)).length =
      MayElicit.Resources.steps .linuxRV) :
    cost (gateCharge charge) (admissionLog α b ring c) ≤ 60 := by
  rw [admissionLog,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costGate,len]
  cases c <;> exact Nat.le_of_ble_eq_true rfl

def selectLog (α : Type) (b : Buffers) (ring : Load .linuxRV) (c : Control)
    (flags : UInt64) (pending : Bool) (n : Nat) : List (Observation (Sum MayElicit.Contract.Observations α)) :=
  (guardLog b flags pending c).map Observation.step ++
    if c.check flags pending (b.q.room-n) then admissionLog α b ring c else []

theorem selectControl (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine)
    (c : Control) (h : Active l a s (guardEntry c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (values : GateValues a.b m gate)
    (outside : ∀ v : Address, untouched .linuxRV a.b v → m v.toNat = bytes a a.initial v.toNat)
    {flags : UInt64} {pending : Bool}
    (bits : Quic.StreamFree.Registered.wordAt m (a.b.connection+72) = flags.toBitVec)
    (sequence : Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = retireWord a.b.q pending)
    (fit : n ≤ a.b.q.room) :
    let log := selectLog rest.Log a.b ring c flags pending n
    let go := c.action flags pending (a.b.q.room-n) gate
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest) log s t ∧
      Active l a t (if go then emitAt c else controlEnd c) n ∧
      (if go then Prepared a m t c else Installed .linuxRV a.b m (bytes a t) (controlSlots a)) ∧
      ∀ charge, cost (gateCharge charge) log ≤ 70 := by
  have data : guardWord a.b s a = flags.toBitVec := by
    have valid : (a.b.connection+72).toNat+8 ≤ 2^64 :=
      subvalid e.geometry.state (flagRange e.geometry).1
    unfold guardWord
    rw [mappedWord valid rfl]
    exact (bank.connectionWord e.geometry (d := 72) (by decide)).trans bits
  have word : mappedBytes (mapping a s) (a.b.connection+224) 8 = retireWord a.b.q pending := by
    have valid : (a.b.connection+224).toNat+8 ≤ 2^64 :=
      subvalid e.geometry.state (e.geometry.connectionRead (i := 224) (by decide))
    rw [mappedWord valid rfl]
    exact (bank.connectionWord e.geometry (d := 224) (by decide)).trans sequence
  obtain ⟨u,first,next,kept⟩ := checkControl e c h bank data word fit
  have start : Route engine .linuxRV a.b (gateChildren a ring rest)
      ((guardLog a.b flags pending c).map Observation.step) s u :=
    .block first (guardScope e flags pending c)
  have bound := guardLength a.b flags pending c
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
    obtain ⟨v,ran,after,len⟩ := throughGate e z rest ctx next kept.2 kept.1 values outside
    obtain ⟨t,done,unchanged,saved,active⟩ := checkGate e ctx after
    refine ⟨t,start.append (ran.append (.block done (resultScope e c))),active,?_,?_⟩
    · have held := after.bank
      rw [← bytes_mem_congr unchanged] at held
      split
      · exact ⟨held,saved⟩
      · exact held
    · intro charge
      rw [costAppend,costSteps]
      exact Nat.add_le_add bound (admissionCost (ring := ring) charge a.b c len)

end Quic.AppFrames.RISCV64
