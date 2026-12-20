import Proofs.QuicStreamOutAdmission
import Proofs.QuicStreamOutRISCV64ControlGuard
import Proofs.QuicStreamOutRISCV64GateCheck


noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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


variable {n : Nat} {gate : MayElicit.Input}

variable {ring : Load .linuxRV} {m : Bytes}

def actionPC (c : Control) : Action → Nat
  | .gate => emitAt c
  | other => guardExit c other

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
    (flags : UInt64) (n : Nat) : List (Observation (Sum MayElicit.Contract.Observations α)) :=
  (guardLog b flags c).map Observation.step ++
    if c.check flags (b.q.room-n) = .gate then admissionLog α b ring c else []

theorem selectControl (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine)
    (c : Control) (h : Active l a s (guardEntry c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (values : GateValues a.b m gate)
    (outside : ∀ v : Address, untouched .linuxRV a.b v → m v.toNat = bytes a a.initial v.toNat)
    {flags : UInt64} (data : guardWord a.b s a = flags.toBitVec) (fit : n ≤ a.b.q.room) :
    let log := selectLog rest.Log a.b ring c flags n
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest) log s t ∧
      Active l a t (actionPC c (c.action flags (a.b.q.room-n) gate)) n ∧
      Installed .linuxRV a.b m (bytes a t) (controlSlots a) ∧
      ∀ charge, cost (gateCharge charge) log ≤ 70 := by
  obtain ⟨u,first,same,next⟩ := checkControl e c h data fit
  have start : Route engine .linuxRV a.b (gateChildren a ring rest)
      ((guardLog a.b flags c).map Observation.step) s u :=
    .block first (guardScope e flags c)
  have kept : Installed .linuxRV a.b m (bytes a u) (controlSlots a) := by
    rw [bytes_mem_congr same];exact bank
  have bound := guardLength a.b flags c
  dsimp only
  rw [selectLog,Control.action]
  by_cases go : c.check flags (a.b.q.room-n) = .gate
  · rw [if_pos go,go]
    rw [go] at next
    let ctx : GateContext := ⟨c,gate,m,n⟩
    obtain ⟨v,ran,after,len⟩ := throughGate e z rest ctx next kept values outside
    obtain ⟨t,done,unchanged,active⟩ := checkGate e ctx after
    refine ⟨t,start.append (ran.append (.block done (resultScope e c))),?_,?_,?_⟩
    · change Active l a t (if permits gate then emitAt c else guardExit c .skip) n at active
      change Active l a t (actionPC c (if permits gate then .gate else .skip)) n
      cases eq : permits gate <;> rw [eq] at active <;> exact active
    · rw [bytes_mem_congr unchanged];exact after.bank
    · intro charge
      rw [costAppend,costSteps]
      exact Nat.add_le_add bound (admissionCost (ring := ring) charge a.b c len)
  · rw [if_neg go,List.append_nil]
    refine ⟨u,start,?_,kept,?_⟩
    · cases state : c.check flags (a.b.q.room-n) <;> rw [state] at next <;>
        first | exact next | contradiction
    · intro charge
      rw [costSteps];omega

end Quic.StreamOut.RISCV64
