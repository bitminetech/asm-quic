import Proofs.QuicOnEEX86Scan

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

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

theorem negotiationBound (p : Profile) (b : Buffers) (cur : Address) (payload : Wire)
    (len : payload.length = 9) (count : α → Nat) :
    cost (charge count) (negotiationLog p b cur payload α) ≤ 360 := by
  have size := protocolBound b p payload len
  unfold negotiationLog
  simp only [costAppend,costSteps]
  have leaf : cost (charge count) [.nested .alpn (.inr (.inl (alpnLog p b payload)))] =
      (alpnLog p b payload).length := by simp [cost,charge]
  rw [leaf]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.add_le_add (Nat.le_refl _) size)) (Nat.le_refl _)) ?_
  sumEvents

theorem visitBound (p : Profile) (b : Buffers) (count : α → Nat) (item : Address × Visit) :
    cost (charge count) (events p b α item) ≤ 400 := by
  obtain ⟨cur,kind⟩ := item
  cases kind with
  | broken n =>
    simp only [events,malformedLog]
    split
    · sumEvents
    · split <;> sumEvents
  | invalid value len =>
    simp only [events,costAppend,costSteps]
    exact Nat.le_trans (Nat.add_le_add (negotiationBound p b cur value len count)
      (Nat.le_refl _)) (Nat.le_of_ble_eq_true rfl)
  | repeated value len | negotiated value len =>
    simp only [events,checkedProtocolLog,costAppend,costSteps]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (negotiationBound p b cur value len count)
      (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_of_ble_eq_true rfl)
  | _ => sumEvents

theorem walkCost (p : Profile) (b : Buffers) (count : α → Nat) (n : Nat) (q : Pending)
    (cur : Address) (xs : Wire) :
    cost (charge count) ((walk n q cur xs).flatMap (events p b α)) ≤ 400 * (n+1) :=
  Nat.le_trans (itineraryCost _ _ (visitBound p b count) _)
    (Nat.mul_le_mul_left _ (walk_length _ _ _ _))

end Quic.OnEE.X86_64
