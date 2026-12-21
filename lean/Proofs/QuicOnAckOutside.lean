import Proofs.QuicOnAckBatch

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (written)

set_option maxRecDepth 30000
set_option maxHeartbeats 400000

variable {p : Profile} {b : Buffers} {v ptr : Address} {m u t : Bytes}
  {d : Batch} {x : DetectLoss.Expected.Input} {i n : Nat} {r : Ring}

theorem outsideWrite (away : ¬ b.state.Contains v) (hit : inside b.state ptr 8)
    (m : Bytes) (x : Address) : written m ptr x v.toNat = m v.toNat := by
  apply if_neg
  intro bad
  exact away ⟨Nat.le_trans hit.1 bad.1,Nat.lt_of_lt_of_le bad.2 hit.2⟩

theorem Rows.preserveOutside {rows : List Receipt} (h : Rows b m ptr rows)
    (g : Geometry p b) (away : ¬ b.state.Contains v) (q : Request) (rs : List Range) (u : Bytes) :
    markRows q.space rs u ptr rows v.toNat = u v.toNat := by
  induction h generalizing u with
  | nil => rfl
  | cons head _ _ ih =>
    rw [markRows,ih]
    unfold updateRow
    split
    · exact outsideWrite away (head.hit g (d := 16) (by decide)) _ _
    · rfl

theorem Batch.Storage.initialOutside (h : d.Storage p b m x) (g : Geometry p b)
    (away : ¬ b.state.Contains v) : d.marked b m v.toNat = m v.toNat := by
  have update : d.updated b m v.toNat = m v.toNat := by
    unfold updated Decision.update
    split
    · rfl
    · exact outsideWrite away (g.priorHit d.k) _ _
  unfold marked
  by_cases zero : Registered.sent b (d.updated b m) = 0
  · rw [h.history.absent zero];exact update
  exact ((h.history.allocated zero).2.2.preserveOutside g away d.q d.ranges _).trans update

theorem Retiring.outside {q : Request} {rs : List Range} {rows : List Receipt}
    (h : Retiring b q rs r rows m i u) (view : RingView b m r rows.length)
    (g : Geometry p b) (away : ¬ b.state.Contains v) : u v.toNat = m v.toNat := by
  induction h with
  | start => rfl
  | @step i row u t prior idx effect ih =>
    unfold Visit at effect
    split at effect
    · obtain ⟨out,rfl,_⟩ := effect
      rw [overlayOutside _ _ away]
      obtain ⟨ok,_⟩ := List.getElem?_eq_some_iff.mp idx
      unfold markSlot batchMark
      split
      · exact ih
      · exact (outsideWrite away ((view.block g ok).hit g (d := 16) (by decide)) _ _).trans ih
    · rw [effect];exact ih

theorem measuredOutside (g : Geometry p b) (away : ¬ b.state.Contains v)
    (q : Request) (z : Evidence) (u : Bytes) : measured b q z u v.toNat = u v.toNat := by
  unfold measured
  cases timing z (receivedAt b u) with
  | sample delta =>
    let a := sampleInput b u delta (delayOf q)
    exact estimateLift (fun (_ : Unit) _ _ => ()) (fun _ mem => mem v.toNat = u v.toNat)
      b.connection (fun h _ ok _ => (outsideWrite away (g.estimateHit ok) _ _).trans h)
      (s := ()) (m := u) rfl (decide (a.prior.first = RTTSample.unset)) a.result
  | _ => rfl

theorem growthOutside (g : Geometry p b) (away : ¬ b.state.Contains v) (view : RingView b m r n)
    (f : Address) (ok : i ≤ n) : growthPrefix b f r u i v.toNat = u v.toNat := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih (by omega)
    rw [growthPrefix,growOne]
    split
    · exact prev
    · have hit := (view.block g ok).hit g (d := 16) (by decide)
      have win := g.connHit (d := 2232) (n := 8) (by decide) (by decide)
      unfold growthEffect GrowthInput.apply
      split
      · split
        · exact (outsideWrite away win _ _).trans ((outsideWrite away hit _ _).trans prev)
        · exact (outsideWrite away hit _ _).trans prev
      · exact (outsideWrite away hit _ _).trans prev

theorem validatedOutside (g : Geometry p b) (away : ¬ b.state.Contains v) (view : RingView b m r n)
    (f : Address) (u : Bytes) : validated b r n f u v.toNat = u v.toNat := by
  have clean : cleaned b r n f u v.toNat = u v.toNat :=
    (outsideWrite away (g.connHit (d := 2216) (by decide) (by decide)) _ _).trans
      ((outsideWrite away (g.connHit (d := 2208) (by decide) (by decide)) _ _).trans
        (growthOutside g away view f (Nat.le_refl _)))
  unfold validated PeerCheck.apply
  split
  · exact clean
  · exact (outsideWrite away (g.connHit (d := 2296) (by decide) (by decide)) _ _).trans clean

theorem Batch.outside (h : d.Valid p b m x) (g : Geometry p b) (effect : d.result b m x t)
    (away : ¬ b.state.Contains v) : t v.toNat = m v.toNat := by
  unfold result at effect
  split at effect
  · rw [effect]
  · rename_i nz
    have store := h.2 nz
    obtain ⟨u,prior,post⟩ := effect
    have prev := (Retiring.outside prior store.sent.view g away).trans (store.initialOutside g away)
    have obs := (measuredOutside g away d.q (d.evidence b m) u).trans prev
    unfold PostScan at post
    split at post
    · rw [post];exact prev
    · split at post
      · rw [post];exact (outsideWrite away g.timerWord _ _).trans obs
      · obtain ⟨w,⟨_,_,_,_,_,frame⟩,rfl⟩ := post
        exact (outsideWrite away g.timerWord _ _).trans
          ((validatedOutside g away store.sent.view _ w).trans ((frame _ away).trans obs))

end Quic.OnAck.Registered
