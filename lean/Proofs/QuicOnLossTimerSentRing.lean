import Expected.QuicOnLossTimerSentRing
import Proofs.QuicOnLossTimerPost

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.SetLossTimer (Space spaceBase)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.CryptoUnacked (address frameOffset packedOffset readWord)

set_option maxHeartbeats 1000000

variable {pr : Profile} {p : Buffers} {q : Space} {m n : Bytes} {r : SentRing}
  {v : Address} {d w : Nat}

theorem Geometry.work16 (g : Geometry pr p) :
    inside (p.stack pr) (p.work pr) 16 := by
  have a := g.work.read
  have b := g.workNext.read
  unfold inside at *
  rw [g.work_nat] at a ⊢
  rw [g.next_nat] at b
  omega

theorem Geometry.conn_nat (g : Geometry pr p) : p.connection.toNat = p.state.toNat + p.conn :=
  offset_nat g.state g.slot (by decide)

theorem Geometry.at_conn (g : Geometry pr p) (fit : d+8 ≤ 2520) :
    (address p.connection d).toNat = p.connection.toNat + d :=
  offset_nat (r := ⟨p.connection,2520⟩) g.connExtent.2 fit (by decide)

theorem Geometry.space_nat (g : Geometry pr p) (q : Space) :
    (spaceBase p.connection q).toNat = p.connection.toNat + Quic.Space.offset q.layout :=
  g.at_conn (d := Quic.Space.offset q.layout) (by cases q <;> decide)

theorem Geometry.cursor_nat (g : Geometry pr p) (q : Space) :
    (Registered.cursor p q).toNat = p.connection.toNat + (Quic.Space.offset q.layout + 384) := by
  unfold Registered.cursor spaceBase
  rw [BitVec.add_assoc,show (384 : Address) = BitVec.ofNat 64 384 by rfl,← BitVec.ofNat_add]
  exact g.at_conn (by cases q <;> decide)

theorem SentInput.ring_nat (h : SentInput p m q r) (g : Geometry pr p) (pos : 0 < r.count) :
    (address p.state r.base).toNat = p.state.toNat + r.base := by
  have count := h.bound
  exact offset_nat g.state (h.fits pos) (by omega)

theorem SentInput.well (h : SentInput p m q r) (g : Geometry pr p) :
    CryptoUnacked.WellFormed (r.layout p pr q) r.slots := by
  refine ⟨g.state,subvalid g.stack g.work16,subvalid g.stack g.pnInput.read,g.stateAlign,
    g.work.aligned,g.pnInput.aligned,g.connAlign,g.slot,?_,h.bound,h.limit,h.head,h.aligned,
    h.fits,?_,fun j hj a b => (h.frames j hj a b).1⟩
  · change (spaceByte q).toNat < 3
    cases q <;> decide
  · intro nonempty x hc hr
    change p.connection.toNat ≤ x.toNat ∧ x.toNat < p.connection.toNat + 2520 at hc
    have first : (address p.state r.base).toNat ≤ x.toNat := hr.1
    rw [h.ring_nat g nonempty] at first
    rw [g.conn_nat] at hc
    have := h.afterTable nonempty
    omega

theorem SentInput.slot_region (h : SentInput p m q r) (g : Geometry pr p)
    {j : Nat} (hj : j < r.count) (fit : d+w ≤ 128) (pos : 0 < w) :
    let x := address (r.slot p j) d
    inside p.arena x w ∧ p.connection.toNat + 2520 ≤ x.toNat := by
  have count := h.bound
  have nonempty : 0 < r.count := by omega
  have span := h.fits nonempty
  have after := h.afterTable nonempty
  have slot := Nat.mod_lt (r.head+j) (show 0 < r.capacity by omega)
  let atByte := r.base + 128*((r.head+j)%r.capacity) + d
  have ok : atByte+w ≤ p.extent := by unfold atByte;omega
  have addr : address (r.slot p j) d = p.state + BitVec.ofNat 64 atByte := by
    simp only [SentRing.slot,address,atByte,BitVec.ofNat_add,BitVec.add_assoc]
  dsimp only
  rw [addr]
  refine ⟨inside_offset g.state ok pos,?_⟩
  have base : (p.state + BitVec.ofNat 64 atByte).toNat = p.state.toNat + atByte :=
    offset_nat g.state ok pos
  rw [base,g.conn_nat]
  unfold atByte
  omega

theorem View.postWord (h : View p n (posted p m q)) (g : Geometry pr p)
    (here : inside p.arena v 8) (away : (spaceBase p.connection q).toNat+8 ≤ v.toNat) :
    wordAt n v = atWord m v := by
  have valid := subvalid g.state here
  have view : wordAt n v = wordAt (posted p m q) v := by
    unfold wordAt
    apply congrArg
    apply StreamDropRx.readLE_agree
    intro i hi
    have loc := offset_nat (r := ⟨v,8⟩) valid (d := i) (w := 1) hi (by decide)
    have same := h _ (.inr (offset_in g.state here hi))
    change (v+BitVec.ofNat 64 i).toNat = v.toNat+i at loc
    rw [loc] at same
    exact same
  exact view.trans (wordPreserved _ _ _ _ (.inl away))

theorem readWord_view (byte : Address → BitVec 8) (m : Bytes)
    (eq : ∀ x, byte x = (m x.toNat).toBitVec) (fit : v.toNat+8 ≤ 2^64) :
    readWord byte v = wordAt m v := by
  unfold readWord wordAt readLE
  congr 2
  apply Vector.ext
  intro i hi
  have addr : (address v i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hi (by decide)
  simp only [Vector.getElem_ofFn,eq,addr,UInt8.ofBitVec_toBitVec]

end Quic.OnLossTimer.Registered
