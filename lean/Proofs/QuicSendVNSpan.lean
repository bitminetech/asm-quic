import Proofs.QuicSendVNSlot
import Expected.QuicCopyContract

namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (addressNat inBounds)

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop}
variable {rd : Words} {m t u : View} {i j k n : Nat} {a src dst : Address}

structure Span (l : Layout) (p : Pointers) (sf valid : Address → Prop)
    (src : Address) (k n : Nat) : Prop where
  slot : Slot l p sf valid
  source : Slice (fun a => Clear p l sf a ∧ valid a) src n
  start : 16 ≤ k
  stop : k+n ≤ l.bodyEnd
  count : n ≤ 32
  position : k < l.size

theorem Slot.inQueue (h : Slot l p sf valid) (hi : i < l.size) :
    ¬Outside (offset l.slot i) l.actions l.extent := by
  have start := h.start
  have fit : l.used+l.size ≤ l.extent := h.fit
  unfold Outside
  rw [h.atNat hi]
  omega

theorem Span.length (h : Span l p sf valid src k n) : k+n ≤ l.size :=
  Nat.le_trans h.stop h.slot.length

theorem Span.bound (h : Span l p sf valid src k n) : (offset l.slot k).toNat+n ≤ 2^64 := by
  rw [h.slot.atNat h.position]
  have := h.length
  have := h.slot.bytes.bound
  omega

theorem Span.hit (h : Span l p sf valid src k n)
    (hit : Quic.Copy.Inside (offset l.slot k) n a) :
    sf a ∧ ¬ Outside a l.actions l.extent ∧ ¬ Outside a l.slot l.size := by
  obtain ⟨i,hi,rfl⟩ := inBounds (r:=⟨offset l.slot k,n⟩) h.bound hit
  change i < n at hi
  change sf (offset (offset l.slot k) i) ∧ ¬ Outside (offset (offset l.slot k) i) l.actions l.extent ∧
    ¬ Outside (offset (offset l.slot k) i) l.slot l.size
  rw [plus]
  have hi' : k+i < l.size := by have := h.length;omega
  exact ⟨(h.slot.bytes.get _ hi').1,h.slot.inQueue hi',fun away => h.slot.apart hi' away rfl⟩

theorem Span.separate (h : Span l p sf valid src k n) :
    Quic.Copy.Separated (offset l.slot k) src n := by
  intro a hit inside
  exact (h.hit hit).2.1 (h.source.allowedAt _ inside).1.2.2

theorem Span.clear (h : Span l p sf valid src k n) (hi : i < n)
    (ha : Clear p l sf a) : offset (offset l.slot k) i ≠ a := by
  rintro rfl
  rw [plus] at ha
  exact h.slot.inQueue (by have := h.length;omega) ha.2.2

theorem Span.copied (h : Span l p sf valid src k n)
    (copy : Quic.Copy.Copied t u (offset l.slot k) src n)
    (prior : ∀ a, Clear p l sf a → t a = m a) :
    collect u (offset l.slot k) n = collect m src n := by
  apply transferred
  intro i hi
  have atDst : (offset (offset l.slot k) i).toNat = (offset l.slot k).toNat+i :=
    addressNat (base:=offset l.slot k) (i:=i) (by have := h.bound;omega)
  have hit : Quic.Copy.Inside (offset l.slot k) n (offset (offset l.slot k) i) := by
    unfold Quic.Copy.Inside;omega
  rw [copy _,if_pos hit,atDst,Nat.add_sub_cancel_left]
  exact prior _ (h.source.get i hi).1

theorem copyOutside (copy : Quic.Copy.Copied t u dst src n) (ha : Outside a dst n) :
    u a = t a := by
  rw [copy _,if_neg (by unfold Quic.Copy.Inside;unfold Outside at ha;omega)]

theorem Slot.route (h : Slot l p sf valid) (g : Geometry rd p l sf valid) :
    Span l p sf valid (p.event+24) 24 32 := by
  have bound := g.event.bound
  have ev : (p.event+24).toNat = p.event.toNat+24 := addressNat (base:=p.event) (i:=24) (by omega)
  refine ⟨h,⟨by omega,?_⟩,by decide,by unfold Layout.bodyEnd;omega,by decide,by have := h.low;omega⟩
  intro a ha;exact g.event.allowedAt _ (by omega)

theorem Slot.source (h : Slot l p sf valid) (g : Geometry rd p l sf valid) :
    Span l p sf valid l.scid 70 l.s := by
  have := h.low
  have := g.sBound
  exact ⟨h,g.scid,by decide,by unfold Layout.bodyEnd packetSize;omega,by omega,by omega⟩

theorem Slot.destination (h : Slot l p sf valid) (g : Geometry rd p l sf valid) :
    Span l p sf valid l.dcid (71+l.s) l.d := by
  have := g.dBound
  have len := h.length
  unfold Layout.bodyEnd packetSize at len
  exact ⟨h,g.dcid,by omega,by unfold Layout.bodyEnd packetSize;omega,by omega,by omega⟩

end Quic.SendVN
