import Proofs.QuicOnAckFuture

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)

/-- Initial ring data and ownership of referenced queues along the portable
    ACK transitions. Later node fields and records are derived below. -/
structure SentStorage (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (rows : List Receipt) (initial : Bytes) : Prop where
  node : NodeTable b initial
  view : RingView b initial r rows.length
  data : ∀ {i : Nat} {row : Receipt}, rows[i]? = some row → RowData b initial (slotPtr b r i) row
  live : ∀ {i : Nat} {row : Receipt}, rows[i]? = some row → row.occupied → LiveRow row
  rights : ∀ {i u row}, Retiring b q rs r rows initial i u → rows[i]? = some row →
    row.newly q.space rs → Nonempty (FrameRights b r i (markSlot b r i row u))

structure Remaining (b : Buffers) (r : Ring) (rows : List Receipt) (i : Nat) (u : Bytes) : Prop where
  node : NodeTable b u
  view : RingView b u r rows.length
  data : ∀ {k row}, i ≤ k → rows[k]? = some row → RowData b u (slotPtr b r k) row

variable {p : Profile} {b : Buffers} {q : Request} {rs : List Range}
  {r : Ring} {rows : List Receipt} {initial u : Bytes} {i : Nat} {row : Receipt}

theorem Remaining.enabled (rem : Remaining b r rows i u) (a : SentStorage b q rs r rows initial)
    (prior : Retiring b q rs r rows initial i u) (idx : rows[i]? = some row) :
    Enabled b q rs r rows.length i row u := by
  refine ⟨⟨rem.view,(List.getElem?_eq_some_iff.mp idx).1,rem.node,rem.data (Nat.le_refl _) idx,
    ?_,?_⟩,a.rights prior idx⟩
  · intro yes
    rw [Receipt.newly_eq row q.space q.delay rs,Bool.and_eq_true] at yes
    exact a.live idx yes.1
  intro yes
  obtain ⟨supply⟩ := a.rights prior idx yes
  exact ⟨supply.toFrameSupply⟩

theorem Retiring.remaining (h : Retiring b q rs r rows initial i u) (g : Geometry p b)
    (a : SentStorage b q rs r rows initial) : Remaining b r rows i u := by
  induction h with
  | start => exact ⟨a.node,a.view,fun _ idx => a.data idx⟩
  | step prior idx effect ih =>
    have ready := ih.enabled a prior idx
    refine ⟨effect.node g ready,effect.view g ready,?_⟩
    intro k next lt atIndex
    exact effect.future g ready lt (List.getElem?_eq_some_iff.mp atIndex).1
      (ih.data (Nat.le_of_succ_le lt) atIndex)

theorem SentStorage.facts (a : SentStorage b q rs r rows initial) (g : Geometry p b) :
    ScanFacts b q rs r rows initial :=
  ⟨fun prev idx => ((prev.remaining g a).enabled a prev idx).toReadySlot,
    fun prev => (prev.remaining g a).view⟩

end Quic.OnAck.Registered
