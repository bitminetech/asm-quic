import Expected.QuicDetectLossDecisions
import Proofs.QuicDetectLossDecisionRule

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m : Bytes} {item : Expected.Slot} {i : Nat}
  {pkt : Packet} {ack : Nat} {a : Input mem p}

def candidateW (a : Input mem p) (item : Expected.Slot) :=
  packetTimeW a item + delayW a.x

theorem deadline_nat (x : Expected.Input) (i : Nat) :
    (deadlineW x i).toNat = deadline x i :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (deadline_fits _ _))

theorem Progress.deadlineWord
    (h : Progress p.extent a.c a.x (stateBytes mem p) i m) (valid : a.x.space ≤ 2) :
    readWord m (timerOffset a.c a.x) = deadlineW a.x i :=
  BitVec.eq_of_toNat_eq ((h.timer (a := a) valid).trans (deadline_nat _ _).symm)

structure PendingTimer (a : Input mem p) (item : Expected.Slot) (i : Nat) : Prop where
  keep : retireSlot a.x item = false
  next : deadlineW a.x (i+1) =
    if (candidateW a item).toNat < (packetTimeW a item).toNat then deadlineW a.x i
    else if (candidateW a item).toNat < (deadlineW a.x i).toNat then candidateW a item
    else deadlineW a.x i

theorem Input.pendingTimer (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt)
    (someAck : a.x.largestAcked = some ack) (selected : eligible a.x.space ack pkt = true)
    (pending : clearSlot a.x pkt = false) : PendingTimer a item i := by
  have notLost : isLost a.x.now (lossDelay a.x.latestRTT a.x.smoothedRTT) ack pkt = false := by
    simpa [clearSlot,someAck,selected] using pending
  obtain ⟨_,latest,smooth⟩ := a.clockValues valid
  have eq := prefix_pending_timer a.x i item ack pkt (latestW a.x) (smoothW a.x)
    (deadlineW a.x i) (packetTimeW a item) atSlot someAck live selected notLost latest smooth
    (a.packetValues valid atSlot live).2.2 (deadline_nat _ _)
  refine ⟨by simp [retireSlot,live,pending],?_⟩
  have result : deadlineW a.x (i+1) = retainDeadline (latestW a.x) (smoothW a.x)
      (deadlineW a.x i) (packetTimeW a item) :=
    BitVec.eq_of_toNat_eq ((deadline_nat _ _).trans eq.symm)
  rw [result]
  unfold retainDeadline wordPending
  change (if (if (candidateW a item).toNat < (packetTimeW a item).toNat then unset
    else candidateW a item).toNat < (deadlineW a.x i).toNat then
      (if (candidateW a item).toNat < (packetTimeW a item).toNat then unset else candidateW a item)
    else deadlineW a.x i) = _
  by_cases wrap : (candidateW a item).toNat < (packetTimeW a item).toNat
  · have max : ¬unset.toNat < (deadlineW a.x i).toNat := by
      have fit := (deadlineW a.x i).isLt
      rw [unset_nat];unfold timerNone;omega
    simp only [if_pos wrap,if_neg max]
  · simp only [if_neg wrap]

theorem PendingTimer.unchanged (r : PendingTimer a item i)
    (same : deadlineW a.x (i+1) = deadlineW a.x i) : deadline a.x (i+1) = deadline a.x i := by
  rw [← deadline_nat,← deadline_nat a.x i,same]

theorem PendingTimer.overflow (r : PendingTimer a item i)
    (wrap : (candidateW a item).toNat < (packetTimeW a item).toNat) :
    deadline a.x (i+1) = deadline a.x i :=
  r.unchanged (r.next.trans (if_pos wrap))

end Quic.DetectLoss.Registered
