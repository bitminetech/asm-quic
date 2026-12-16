import Expected.QuicDetectLossDecisions
import Proofs.QuicDetectLossRowValues

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem : Bytes} {item : Expected.Slot} {i : Nat}
  {pkt : Packet} {x : Expected.Input} {now : Nat}

def SpanBound (s : Option SpanSweep) (now : Nat) : Prop :=
  ∀ old, s = some old → 0 < old.earliest ∧ old.earliest ≤ now ∧ old.last ≤ now ∧ old.best ≤ now

def future (rows : List HistoryEntry) (now : Nat) :=
  rows.dropWhile (fun row => decide (row.timeSent < now))

def extendSpan (s : Option SpanSweep) (bar now : Nat) : SpanSweep :=
  let start := startTime s bar now
  ⟨start,now,max (bestSpan s) (now-start)⟩

theorem cursor_next (q : List HistoryEntry × Option SpanSweep) (now : Nat) :
    cursorStep q now = (future q.1 now, some (extendSpan q.2 (crossed q.1 now) now)) := by
  obtain ⟨rows,s⟩ := q
  cases s with
  | none =>
    change (_,some (⟨now,now,0⟩ : SpanSweep)) = (_,some ⟨now,now,max 0 (now-now)⟩)
    rw [Nat.sub_self,Nat.max_self];rfl
  | some _ => rfl

theorem Input.prefixBefore (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt) :
    ∀ y ∈ prefixPackets a.x i, y.timeSent ≤ pkt.timeSent := by
  have order := (a.data valid).ordered
  rw [← List.take_append_drop i a.x.occupied,List.filterMap_append] at order
  have atNext : pkt ∈ (a.x.occupied.drop i).filterMap Expected.Slot.live := by
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp atSlot
    rw [List.drop_eq_getElem_cons hi,eq,List.filterMap_cons,live]
    exact List.mem_cons_self
  intro y mem
  exact (List.pairwise_append.mp order).2.2 y mem pkt atNext

theorem Input.lostBefore (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt) :
    ∀ y ∈ (prefixResult a.x i).lost, y.timeSent ≤ pkt.timeSent := by
  have before := a.prefixBefore valid atSlot live
  unfold prefixResult detectAndRemove
  cases a.x.largestAcked with
  | none => simp
  | some ack =>
    intro y mem
    exact before y (List.mem_filter.mp (List.mem_filter.mp mem).1).1

theorem SpanBound.extend {s : Option SpanSweep} (valid : SpanBound s now) (bar t : Nat)
    (pos : 0 < t) (le : t ≤ now) : SpanBound (some (extendSpan s bar t)) now := by
  intro old eq
  cases Option.some.inj eq
  cases s with
  | none => simp [extendSpan,startTime,bestSpan,pos,le]
  | some prior =>
    obtain ⟨lo,both,hi,best⟩ := valid prior rfl
    simp only [extendSpan,startTime,bestSpan]
    split <;> (try split) <;> omega

theorem Input.spanBound (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt) :
    SpanBound (prefixCursor a.x i).2 pkt.timeSent := by
  have prior := a.lostBefore valid atSlot live
  have fold (ts : List Nat) (q : List HistoryEntry × Option SpanSweep)
      (good : ∀ t ∈ ts, 0 < t ∧ t ≤ pkt.timeSent) (ok : SpanBound q.2 pkt.timeSent) :
      SpanBound (ts.foldl cursorStep q).2 pkt.timeSent := by
    induction ts generalizing q with
    | nil => exact ok
    | cons t tail ih =>
      apply ih (cursorStep q t) (fun u hu => good u (List.mem_cons_of_mem _ hu))
      rw [cursor_next]
      have ⟨lo,hi⟩ := good t List.mem_cons_self
      exact ok.extend _ t lo hi
  have initial : SpanBound none pkt.timeSent := fun _ eq => by cases eq
  unfold prefixCursor
  cases a.x.firstRTT with
  | none => exact initial
  | some first =>
    refine fold _ _ ?_ initial
    intro t ht
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp ht
    obtain ⟨old,yes⟩ := List.mem_filter.mp mem
    have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
    exact ⟨by omega,prior y old⟩

end Quic.DetectLoss.Registered
