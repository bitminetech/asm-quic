import Proofs.QuicFramesOutX86ThroughAck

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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def throughAckCharge {α : Type} (charge : α → Nat) :=
  pendingCharge (ackCharge AckFrame.X86_64.charge charge)

theorem ackEmissionBound (os : OS) {α : Type} (charge : α → Nat) (b : Buffers) (es : AckLog)
    (bound : AckFrame.Registered.cost AckFrame.X86_64.charge es ≤ 4096) :
    cost (throughAckCharge charge) (ackEmission os α b es) ≤ 4120 := by
  have arg : (ackSetupLog os.profile b).length ≤ 10 := Nat.le_of_ble_eq_true rfl
  have branch : (ackTail os.profile b).length ≤ 13 := by
    unfold ackTail
    split <;> exact Nat.le_of_ble_eq_true rfl
  have edge : cost (throughAckCharge charge) [.step (callEvent os.profile b .ack)] = 1 := rfl
  have child : cost (throughAckCharge charge) [.nested .ack (.inr (.inl es))] =
      AckFrame.Registered.cost AckFrame.X86_64.charge es := rfl
  simp only [ackEmission,costAppend,costSteps,edge,child]
  omega

theorem ackTraceBound {α : Type} (charge : α → Nat) (g : Geometry os.profile a.b) :
    cost (throughAckCharge charge) (ackTrace α a g) ≤ 32*a.b.slots.length + 4216 := by
  have opt : cost (throughAckCharge charge) (ackOptional os α a.b g) ≤ 4120 := by
    unfold ackOptional
    split
    · split
      · exact Nat.zero_le _
      · next first rest shape =>
        exact ackEmissionBound os charge _ _ (ackHistoryBound os a.b (g.ranges first rest shape))
    · exact Nat.zero_le _
  have decision : cost (throughAckCharge charge) (decisionTrace (Sum AckLog α) a) ≤
      32*a.b.slots.length + 96 := decisionBound (ackCharge AckFrame.X86_64.charge charge) a
  rw [ackTrace,costAppend]
  omega

end Quic.FramesOut.X86_64
