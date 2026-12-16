import Proofs.QuicDetectLossFirstSample

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m : Bytes} {item : Expected.Slot} {i : Nat}
  {x : Expected.Input} {a : Input mem p} {rows : List HistoryEntry} {row : HistoryEntry}

def TailRows (x : Expected.Input) (rows : List HistoryEntry) :=
  ∃ past, x.history = past ++ rows

theorem TailRows.length (h : TailRows x rows) : rows.length ≤ x.history.length := by
  obtain ⟨past,r⟩ := h
  rw [r,List.length_append];omega

theorem TailRows.tail (h : TailRows x (row :: rows)) : TailRows x rows := by
  obtain ⟨past,r⟩ := h
  exact ⟨past ++ [row],by rw [List.append_assoc,r];rfl⟩

theorem TailRows.drop (h : TailRows x rows) (pred : HistoryEntry → Bool) :
    TailRows x (rows.dropWhile pred) := by
  obtain ⟨past,r⟩ := h
  exact ⟨past ++ rows.takeWhile pred,by rw [List.append_assoc,List.takeWhile_append_dropWhile,r]⟩

theorem prefix_tail (x : Expected.Input) (i : Nat) : TailRows x (prefixCursor x i).1 := by
  have init : TailRows x x.history := ⟨[],rfl⟩
  have fold (ts : List Nat) (q : List HistoryEntry × Option SpanSweep) (h : TailRows x q.1) :
      TailRows x (ts.foldl cursorStep q).1 := by
    induction ts generalizing q with
    | nil => exact h
    | cons v vs ih =>
      apply ih (cursorStep q v)
      exact h.drop (fun r => decide (r.timeSent < v))
  unfold prefixCursor
  cases x.firstRTT with
  | none => exact init
  | some _ => exact fold _ _ init

def rowIndex (x : Expected.Input) (rows : List HistoryEntry) := x.history.length - rows.length
def rowOffset (r : Ring) (x : Expected.Input) (rows : List HistoryEntry) :=
  r.historyBase + 24 * rowIndex x rows

theorem TailRows.head (h : TailRows x (row :: rows)) :
    x.history[rowIndex x (row :: rows)]? = some row := by
  obtain ⟨past,r⟩ := h
  have idx : rowIndex x (row :: rows) = past.length := by
    unfold rowIndex;rw [r,List.length_append];omega
  rw [idx,r,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem TailRows.advance (h : TailRows x (row :: rows)) (p : Buffers) (r : Ring) :
    rowPtr p r x (row :: rows) + 24 = rowPtr p r x rows := by
  have le := h.length
  rw [List.length_cons] at le
  have step : 24*(x.history.length - rows.length) =
      24*(x.history.length - (row :: rows).length) + 24 := by rw [List.length_cons];omega
  unfold rowPtr
  rw [step,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem Input.rowsFit (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (tail : TailRows a.x rows) :
    rows.length < 2^64 := by
  have top := (a.occupied valid atSlot).trailer.count
  exact Nat.lt_of_le_of_lt tail.length (top ▸ BitVec.isLt _)

theorem Input.rowField (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (tail : TailRows a.x (row :: rows))
    (j : Nat) (fit : j+8 ≤ 24) (al : j%8 = 0) :
    Field p (rowPtr p a.ring a.x (row :: rows) + BitVec.ofNat 64 j)
      (rowOffset a.ring a.x (row :: rows)+j) := by
  have tr := (a.occupied valid atSlot).trailer
  obtain ⟨align,room⟩ := tr.storage
  have cap := tr.bounded
  have bound : rowIndex a.x (row :: rows) < a.x.history.length :=
    (List.getElem?_eq_some_iff.mp tail.head).1
  unfold rowOffset
  refine ⟨?_,by omega,by omega⟩
  rw [rowPtr,historyPtr,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,
    BitVec.add_assoc]
  rfl

theorem Stable.rowWord (h : Stable a i m) (valid : a.x.space ≤ 2) (store : Storage a)
    (atSlot : a.x.occupied[i]? = some item) (tail : TailRows a.x (row :: rows))
    (j : Nat) (fit : j+8 ≤ 24) :
    readWord m (rowOffset a.ring a.x (row :: rows)+j) =
      readWord (stateBytes mem p) (rowOffset a.ring a.x (row :: rows)+j) := by
  have cap := (a.occupied valid atSlot).trailer.bounded
  have bound : rowIndex a.x (row :: rows) < a.x.history.length :=
    (List.getElem?_eq_some_iff.mp tail.head).1
  have ne : a.x.occupied ≠ [] := by intro no;simp [no] at atSlot
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  apply StreamDropRx.readLE_agree
  intro k hk
  unfold rowOffset
  rw [Nat.add_assoc,Nat.add_assoc]
  exact h.history valid store ne _ (by omega)

end Quic.DetectLoss.Registered
