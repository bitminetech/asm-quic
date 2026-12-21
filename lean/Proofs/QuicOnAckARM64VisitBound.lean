import Proofs.QuicOnAckARM64VisitSent
import Proofs.QuicOnAckCost

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

open Quic.DetectLoss.Registered (Ring)

variable {ring : Ring} {count i : Nat} {row : Receipt} {rs : List Range}

def sentCharge {α : Type} (charge : α → Nat) :=
  spaceCharge (recordCharge (Sum.elim RecordGone.ARM64.History.count charge))

theorem slotCost {α : Type} (charge : α → Nat) (a : Invocation os) :
    cost (sentCharge charge) (retireSlotLog (Sum RecordGone.ARM64.History α) a) ≤ 32 := by
  unfold retireSlotLog
  simp only [costAppend,costSteps]
  cases os <;> exact of_decide_eq_true rfl

theorem removeCost {α : Type} (charge : α → Nat) (a : Invocation os) (log : RecordGone.ARM64.History) :
    cost (sentCharge charge) (removeLog α a log) ≤ 16 + log.count := by
  unfold removeLog
  simp only [costAppend,costSteps]
  have call : cost (sentCharge charge) (goneRoute α a log) = 1 + log.count := by
    change 1 + (log.count + 0) = _
    rfl
  rw [call]
  simp only [offsetsLog,prepareGoneLog,resumeScanLog,List.length_cons,List.length_nil]
  omega

theorem visitSentBound {α : Type} (charge : α → Nat) (a : Invocation os)
    (q : Request) (rs : List Range) (ring : Ring) (i : Nat) (row : Receipt) (top : Address)
    {log : Option RecordGone.ARM64.History} (shown : Called RecordGone.ARM64.History.count a.b q rs row log) :
    cost (sentCharge charge) (visitSentLog α a q rs ring i row top log) ≤ visitLimit a.b rs := by
  have slot := slotCost charge a
  have test := inspectBound os.profile a.b (slotPtr a.b ring i) row q rs top
  unfold visitSentLog visitLimit
  rw [costAppend,costAppend,costSteps]
  unfold Called at shown
  split at shown
  · obtain ⟨c,rfl,bound⟩ := shown
    have call := removeCost charge a c
    dsimp only
    omega
  subst log
  have zero : cost (sentCharge charge) [] = 0 := rfl
  dsimp only
  omega

end Quic.OnAck.ARM64
