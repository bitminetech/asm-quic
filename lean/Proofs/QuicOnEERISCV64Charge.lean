import Proofs.QuicOnEERISCV64Scan

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {α : Type}

set_option linter.unusedSimpArgs false

private theorem single (count : α → Nat) (k : Callee) (log : α) :
    cost count [.nested k log] = count log := by simp [cost]

local macro "sumEvents" : tactic =>
  `(tactic|
    (simp only [events,checkedParametersLog,classifyLog,protocolLog,extensionLog,headerLog,
      readTagLog,readLengthLog,safeLog,fieldLog,decodeLog,costAppend,costSteps,single,charge]
     exact Nat.le_of_ble_eq_true rfl))

theorem negotiationBound (b : Buffers) (cur : Address) (payload : Wire)
    (len : payload.length = 9) (count : α → Nat) :
    cost (charge count) (negotiationLog b cur payload α) ≤ 360 := by
  have size := protocolBound b payload len
  unfold negotiationLog
  simp only [costAppend,costSteps]
  have leaf : cost (charge count) [.nested .alpn (.inr (.inl (alpnLog b payload)))] =
      (alpnLog b payload).length := by simp [cost,charge]
  rw [leaf]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.add_le_add (Nat.le_refl _) size)) (Nat.le_refl _)) ?_
  sumEvents

theorem visitBound (b : Buffers) (count : α → Nat) (item : Address × Visit) :
    cost (charge count) (events b α item) ≤ 400 := by
  obtain ⟨cur,kind⟩ := item
  cases kind with
  | broken n =>
    simp only [events,malformedLog]
    split
    · sumEvents
    · split <;> sumEvents
  | invalid value len =>
    simp only [events,costAppend,costSteps]
    exact Nat.le_trans (Nat.add_le_add (negotiationBound b cur value len count)
      (Nat.le_refl _)) (Nat.le_of_ble_eq_true rfl)
  | repeated value len | negotiated value len =>
    simp only [events,checkedProtocolLog,costAppend,costSteps]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (negotiationBound b cur value len count)
      (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_of_ble_eq_true rfl)
  | _ => sumEvents

theorem walkCost (b : Buffers) (count : α → Nat) (n : Nat) (q : Pending)
    (cur : Address) (xs : Wire) :
    cost (charge count) ((walk n q cur xs).flatMap (events b α)) ≤ 400 * (n+1) :=
  Nat.le_trans (itineraryCost _ _ (visitBound b count) _)
    (Nat.mul_le_mul_left _ (walk_length _ _ _ _))

end Quic.OnEE.RISCV64
