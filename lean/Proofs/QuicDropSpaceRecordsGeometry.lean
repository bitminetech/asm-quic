import Proofs.QuicDropSpaceRecordsSimulation
import Expected.QuicRecordAtContract

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
abbrev w (n : Nat) := BitVec.ofNat 64 n

theorem wn {n : Nat} (bound : n < 2^64) : (w n).toNat = n := Nat.mod_eq_of_lt bound

theorem add (b : Address) (i j : Nat) : offset b i + w j = offset b (i+j) := by
  simp only [offset,w,BitVec.ofNat_add,BitVec.add_assoc]

theorem fits {r : Region} (valid : r.Valid) {i n : Nat} (room : i+n ≤ r.size) (pos : 0 < n) :
    Fits r (offset r.base i) n := by
  unfold Region.Valid at valid
  simp only [Fits,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Fits.valid {r : Region} {x : Address} {n : Nat} (h : Fits r x n) (v : r.Valid) :
    (Region.mk x n).Valid := Nat.le_trans h.2 v

theorem Fits.atByte {r : Region} {x : Address} {n : Nat} (h : Fits r x n) (v : r.Valid)
    (j : Nat) (hj : j < n) : r.Contains (offset x j) := by
  obtain ⟨lo,hi⟩ := h
  unfold Region.Valid at v
  simp only [Region.Contains,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem separate {r t : Region} (v : r.Valid) (u : t.Valid) (apart : r.Disjoint t)
    {x y : Address} {n m : Nat} (h : Fits r x n) (e : Fits t y m) :
    ∀ i < n, ∀ j < m, offset x i ≠ offset y j := by
  intro i hi j hj eq
  exact apart _ (h.atByte v i hi) (eq.symm ▸ e.atByte u j hj)

def args (r : Ring) (i : Nat) : Quic.RecordAt.Registered.Input :=
  ⟨w r.records,w r.capacity,w r.head,w i⟩

variable {p : Profile} {a : Input} {l : Layout a.q a.r} {loan : Loan}

theorem Valid.ext (v : Valid p a l loan) : a.b.ram.Valid := v.state ▸ v.layout.stateValid
theorem Valid.room (v : Valid p a l loan) : a.q.connection + 2520 ≤ a.b.extent := by
  have h := Nat.le_trans (connectionRoom v.layout) v.layout.tableRoom
  rw [v.state,connectionSize] at h
  exact h

theorem Valid.info (v : Valid p a l loan) {i : Nat} (hi : i < a.r.count) :
    a.r.infoOffset i + 8 ≤ a.b.extent := by
  have h := Nat.le_trans (infoRoom v.layout i hi).2 v.layout.recordsWithin
  rw [v.state] at h
  exact h

theorem Valid.slot (v : Valid p a l loan) {j : Nat} (hj : j < a.r.capacity) :
    a.r.records + 128*j + 16 + 8 ≤ a.b.extent := by
  have within := v.layout.recordsWithin
  rw [v.state] at within
  change _ ≤ a.b.extent at within
  have room : 128 * a.r.capacity ≤ l.recordsExtent := v.layout.recordsRoom
  omega

theorem Valid.connAligned (v : Valid p a l loan) : (conn a.b a.q).toNat % 8 = 0 := by
  have ext : a.b.state.toNat + a.b.extent ≤ 2^64 := v.ext
  have h := v.room
  have al := v.layout.stateAligned
  rw [v.state] at al
  change a.b.state.toNat % 8 = 0 at al
  have eq : a.q.connection = 1480 + 2520*l.connectionIndex := v.layout.connectionOffset
  simp only [conn,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Valid.small (v : Valid p a l loan) :
    a.r.head < 2^64 ∧ a.r.capacity < 2^64 ∧ a.r.count < 2^64 := by
  have cap : a.r.capacity ≤ 131071 := v.layout.capacityBound
  have := v.layout.ringHead
  have := v.layout.ringOccupied
  omega

theorem Valid.lookup (v : Valid p a l loan) {i : Nat} (hi : i < a.r.count) :
    Quic.RecordAt.RingLayout (w a.r.records) (w a.r.head) (w a.r.capacity) (w i) ∧
    Quic.RecordAt.Registered.Position (args a.r i) ∧
    (args a.r i).word = w (position a.r i) := by
  have ext : a.b.state.toNat + a.b.extent ≤ 2^64 := v.ext
  have within := v.layout.recordsWithin
  rw [v.state] at within
  change _ ≤ a.b.extent at within
  have room : 128*a.r.capacity ≤ l.recordsExtent := v.layout.recordsRoom
  have cap : a.r.capacity ≤ 131071 := v.layout.capacityBound
  have head := v.layout.headLt (by omega)
  have occ := v.layout.ringOccupied
  have rb := wn (n := a.r.records) (by omega)
  have hb := wn (n := a.r.head) (by omega)
  have cb := wn (n := a.r.capacity) (by omega)
  have ib := wn (n := i) (by omega)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,.scan a.r.count ?_ ?_,?_⟩
  · rw [cb]; exact cap
  · rw [hb,cb]; exact head
  · rw [ib,cb]; omega
  · rw [rb]; exact v.layout.recordsAligned
  · rw [rb,cb]; omega
  · exact ib.symm ▸ hi
  · change _ ≤ (w a.r.capacity).toNat
    rw [cb]; exact occ
  · change w ((w a.r.records).toNat + ((w a.r.head).toNat + (w i).toNat) %
        (w a.r.capacity).toNat * 128) = _
    rw [rb,hb,ib,cb,Nat.mul_comm _ 128]
    rfl

theorem Valid.fields (v : Valid p a l loan) {i : Nat} (hi : i < a.r.count) :
    a.key.record i = publicRecord (DropSpaceRecords.info (progress a.data a.q a.r i) a.r i) := by
  rw [infoCurrent v.layout a.data hi]
  simp only [Input.key,if_pos hi,DropSpaceRecords.info]

end Registered

end Quic.DropSpaceRecords
