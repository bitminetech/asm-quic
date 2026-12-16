import Proofs.QuicDetectLossRowData

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m : Bytes} {item : Expected.Slot} {i : Nat}
  {a : Input mem p} {rows : List HistoryEntry} {row : HistoryEntry}

def rowTime (row : HistoryEntry) := BitVec.ofNat 64 row.timeSent

def rowInfo (a : Input mem p) (tail : List HistoryEntry) :=
  readWord (stateBytes mem p) (rowOffset a.ring a.x tail+16)

theorem Input.rowsEmpty (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (tail : TailRows a.x rows) :
    BitVec.ofNat 64 rows.length = 0 ↔ rows = [] := by
  have fits := a.rowsFit valid atSlot tail
  constructor
  · intro eq
    have nat := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at nat
    exact List.length_eq_zero_iff.mp nat
  · intro eq;rw [eq];rfl

theorem Input.historyData (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (tail : TailRows a.x (row :: rows)) :
    readWord (stateBytes mem p) (rowOffset a.ring a.x (row :: rows)+8) = rowTime row ∧
    (rowTime row).toNat = row.timeSent ∧
    (rowInfo a (row :: rows) &&& 4 != 0) = row.acknowledged := by
  have data := (a.occupied valid atSlot).trailer.entries tail.head
  obtain ⟨_,stamp,_,_,flag⟩ := data
  have time : (readWord (stateBytes mem p) (rowOffset a.ring a.x (row :: rows)+8)).toNat =
      row.timeSent := stamp.symm
  have eq : readWord (stateBytes mem p) (rowOffset a.ring a.x (row :: rows)+8) = rowTime row := by
    rw [rowTime,← time,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨eq,by rw [←eq];exact time,?_⟩
  refine (RingTidy.mask_bit (rowInfo a (row :: rows)) 2 (by decide)).trans ?_
  rw [BitVec.getLsbD,flag]
  change (rowInfo a (row :: rows)).toNat.testBit 2 = ((rowInfo a (row :: rows)).toNat / 4 % 2 == 1)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem rows_count_step (row : HistoryEntry) (rows : List HistoryEntry) :
    BitVec.ofNat 64 (row :: rows).length - 1 = BitVec.ofNat 64 rows.length := by
  rw [List.length_cons,← cursor_add,BitVec.add_sub_cancel]

end Quic.DetectLoss.Registered
