import Proofs.QuicOnAckAgreement
import Proofs.QuicOnAckOutside
import Expected.QuicOnAckLimits

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {p : Profile} {d : Batch} {b : Buffers} {m out : Bytes} {x : DetectLoss.Expected.Input}

theorem Batch.Storage.account (h : d.Storage p b m x) (g : Geometry p b) : d.Accounting b m := by
  have view := h.sent.view
  refine ⟨(Nat.zero_add _).symm.trans h.pairs.count,⟨view.bounded,view.limit,view.fits⟩,
    fun _ _ lt ok => view.distinct lt ok,?_,h.receipts,d.matchingFilter,?_⟩
  · have before : Rows b (d.updated b m) (historyBase b (d.updated b m)) d.hist := by
      by_cases empty : Registered.sent b (d.updated b m) = 0
      · rw [h.history.absent empty];exact .nil _
      exact (h.history.allocated empty).2.2
    exact before.marked g _ _
  · intro i row before after prior idx effect
    have ready := (prior.remaining g h.sent).enabled h.sent prior idx
    unfold Visit at effect
    split <;> rename_i yes
    · rw [if_pos yes] at effect
      obtain ⟨_,_,result⟩ := effect
      obtain ⟨loan⟩ := ready.rights yes
      exact result.accounting loan (prepareRetirement g ready.node ready.view ready.index
        ready.data (ready.live yes)) g
    · exact (if_neg yes).mp effect

theorem Geometry.fieldsApart (g : Geometry p b) {i j : Nat} (fit : j+8 ≤ 2520) (lt : i+8 ≤ j) :
    (b.connection + BitVec.ofNat 64 i).toNat + 8 ≤ (b.connection + BitVec.ofNat 64 j).toNat := by
  have valid := subvalid g.state g.connRegion
  rw [offset_nat valid (d := i) (w := 8) (by change i+8 ≤ 2520;omega) (by decide),offset_nat valid fit (by decide)]
  omega

theorem published (g : Geometry p b) {r : Ring} (lt : r.head < r.capacity) (n : Nat)
    (f : Address) (w : Bytes) :
    Batch.Published b r n f w (rearmed b (validated b r n f w)) := by
  let u := cleaned b r n f w
  have earlier {i : Nat} (lo : i+8 ≤ 2296) :
      wordAt (rearmed b (validated b r n f w)) (b.connection+BitVec.ofNat 64 i) =
        wordAt u (b.connection+BitVec.ofNat 64 i) := by
    unfold rearmed
    refine (wordPreserved (validated b r n f w) (b.connection+2304) _ _
      (.inr (g.fieldsApart (i := i) (j := 2304) (by decide) (by omega)))).trans ?_
    change wordAt ((peerCheck b u).apply b u) _ = _
    unfold PeerCheck.apply
    split
    · rfl
    · exact wordPreserved _ _ _ _ (.inr (g.fieldsApart (j := 2296) (by decide) lo))
  refine ⟨(earlier (i := 2208) (by decide)).trans ?_,(earlier (i := 2216) (by decide)).trans ?_,
    Nat.mod_lt _ (by omega),Nat.sub_le _ _,?_,wordWritten _ _ _⟩
  · exact (wordPreserved _ _ _ _ (.inr (g.fieldsApart (i := 2208) (j := 2216)
      (by decide) (by decide)))).trans (wordWritten _ _ _)
  · exact wordWritten _ _ _
  · exact (wordPreserved _ _ _ _ (.inr (g.fieldsApart (i := 2296) (j := 2304)
      (by decide) (by decide)))).trans (checkCounter _ _ _)

theorem Batch.commit (h : d.Valid p b m x) (g : Geometry p b) (effect : d.result b m x out) :
    d.Commit b m x out := by
  unfold result at effect
  unfold Commit
  split <;> rename_i nz
  · exact (if_pos nz).mp effect
  rw [if_neg nz] at effect
  obtain ⟨u,prev,post⟩ := effect
  refine ⟨u,prev,?_⟩
  unfold PostScan at post
  split <;> rename_i fresh
  · exact (if_pos fresh).mp post
  rw [if_neg fresh] at post
  split <;> rename_i short
  · rw [if_pos short] at post
    rw [post]
    exact ⟨wordWritten _ _ _,wordPreserved _ _ _ _ (.inr (g.fieldsApart (i := 2296)
      (j := 2304) (by decide) (by decide)))⟩
  rw [if_neg short] at post
  obtain ⟨w,det,rfl⟩ := post
  exact ⟨w,det,published g ((h.2 nz).later _ prev short).1 _ _ _⟩

end Quic.OnAck.Registered
