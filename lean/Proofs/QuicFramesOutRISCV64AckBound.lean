import Proofs.QuicFramesOutRISCV64ThroughAck

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def throughAckCharge {α : Type} (charge : α → Nat) :=
  pendingCharge (ackCharge AckFrame.RISCV64.charge charge)

theorem ackEmissionBound {α : Type} (charge : α → Nat) (b : Buffers) (es : AckLog)
    (bound : AckFrame.Registered.cost AckFrame.RISCV64.charge es ≤ 4096) :
    cost (throughAckCharge charge) (ackEmission α b es) ≤ 4120 := by
  have arg : (ackSetupLog b).length ≤ 10 := Nat.le_of_ble_eq_true rfl
  have branch : (ackTail b).length ≤ 13 := by
    unfold ackTail
    split <;> exact Nat.le_of_ble_eq_true rfl
  have edge : cost (throughAckCharge charge) [.step (callEvent b .ack)] = 1 := rfl
  have child : cost (throughAckCharge charge) [.nested .ack (.inr (.inl es))] =
      AckFrame.Registered.cost AckFrame.RISCV64.charge es := rfl
  simp only [ackEmission,costAppend,costSteps,edge,child]
  omega

theorem ackTraceBound {α : Type} (charge : α → Nat) (g : Geometry .linuxRV a.b) :
    cost (throughAckCharge charge) (ackTrace α a g) ≤ 32*a.b.slots.length + 4216 := by
  have opt : cost (throughAckCharge charge) (ackOptional α a.b g) ≤ 4120 := by
    unfold ackOptional
    split
    · split
      · exact Nat.zero_le _
      · next first rest shape =>
        exact ackEmissionBound charge _ _ (ackHistoryBound a.b (g.ranges first rest shape))
    · exact Nat.zero_le _
  have decision : cost (throughAckCharge charge) (decisionTrace (Sum AckLog α) a) ≤
      32*a.b.slots.length + 96 := decisionBound (ackCharge AckFrame.RISCV64.charge charge) a
  rw [ackTrace,costAppend]
  omega

end Quic.FramesOut.RISCV64
