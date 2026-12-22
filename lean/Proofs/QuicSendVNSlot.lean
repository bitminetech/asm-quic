import Proofs.QuicSendVNReserve
namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (address addressNat)
set_option maxHeartbeats 1400000

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop}
variable {rd : Words} {m t u : View} {i j k n : Nat} {a : Address}

def Layout.bodyEnd (l : Layout) := 64 + packetSize l.d l.s

structure Slot (l : Layout) (p : Pointers) (sf valid : Address → Prop) : Prop where
  fit : l.fits
  length : l.bodyEnd ≤ l.size
  low : 80 ≤ l.size
  high : l.size ≤ 120
  start : l.slot.toNat = l.actions.toNat + l.used
  aligned : l.slot.toNat % 8 = 0
  bytes : Slice (fun a => sf a ∧ Outside a (p.node+256) 8 ∧ valid a) l.slot l.size
  before : (l.actions+16).toNat + 8 ≤ l.slot.toNat
  count : Slice (fun a => sf a ∧ Outside a (p.node+256) 8 ∧ valid a) (l.actions+16) 8

theorem Geometry.slot (g : Geometry rd p l sf valid) (fit : l.fits) : Slot l p sf valid := by
  have room : l.used + l.size ≤ l.extent := fit
  have lim := g.queue.bound
  have used := g.used
  have al := g.queueAlign
  have ac := g.countAlign
  obtain ⟨lo,hi,_⟩ := actionBounds g.dBound g.sBound
  change 80 ≤ l.size at lo
  have start : l.slot.toNat = l.actions.toNat + l.used :=
    addressNat (base:=l.actions) (i:=l.used) (by omega)
  have cnt : (l.actions+16).toNat = l.actions.toNat + 16 :=
    addressNat (base:=l.actions) (i:=16) (by omega)
  refine ⟨fit,?_,lo,hi,start,?_,⟨by omega,?_⟩,?_,⟨by omega,?_⟩⟩
  · unfold Layout.size Layout.bodyEnd actionSize packetSize
    omega
  · unfold Layout.used at start
    omega
  · intro a ha;exact g.queue.allowedAt _ (by omega)
  · unfold Layout.used at start
    omega
  · intro a ha;exact g.queue.allowedAt _ (by omega)

theorem Slot.atNat (h : Slot l p sf valid) (hi : i < l.size) :
    (offset l.slot i).toNat = l.slot.toNat + i :=
  addressNat (base:=l.slot) (i:=i) (by have := h.bytes.bound;omega)

theorem Slot.atList (l : Layout) (i : Nat) :
    offset l.slot i = offset l.actions (l.used+i) := plus _ _ _

theorem Slot.disjoint (h : Slot l p sf valid) (hi : i < l.size) (hj : j+n ≤ l.size)
    (apart : i < j ∨ j+n ≤ i) : Outside (offset l.slot i) (offset l.slot j) n := by
  unfold Outside
  by_cases positive : 0 < n
  · rw [h.atNat hi,h.atNat (by omega)];omega
  · omega

theorem Slot.apart (h : Slot l p sf valid) (hi : i < l.size)
    (ha : Outside a l.slot l.size) : a ≠ offset l.slot i := by
  rintro rfl
  unfold Outside at ha
  rw [h.atNat hi] at ha
  omega

def Changed (sf : Address → Prop) (a : Address) (n : Nat) (m t : View) :=
  ∀ b, sf b → Outside b a n → t b = m b

theorem Reserved.update (h : Reserved l m t sf) (slot : Slot l p sf valid)
    (lo : 16 ≤ i) (hi : i+n ≤ l.bodyEnd)
    (changed : Changed sf (offset l.slot i) n t u) : Reserved l m u sf := by
  have len := slot.length
  have start := slot.before
  have low := slot.low
  refine ⟨h.room,?_,?_,?_,?_,?_⟩
  · intro j hj
    refine (changed _ (slot.count.get j hj).1 ?_).trans (h.count j hj)
    unfold Outside
    by_cases pos : 0 < n
    · have cnt : (offset (l.actions+16) j).toNat = (l.actions+16).toNat+j :=
        addressNat (base:=l.actions+16) (i:=j) (by have := slot.count.bound;omega)
      rw [cnt,slot.atNat (by omega)];omega
    · omega
  · intro j hj
    exact (changed _ (slot.bytes.get _ (by omega : j < l.size)).1
      (slot.disjoint (by omega) (by omega) (.inl (by omega)))).trans (h.length j hj)
  · intro j hj
    refine Eq.trans ?_ (h.kind j hj)
    change u (offset (offset l.slot 8) j) = t (offset (offset l.slot 8) j)
    rw [plus]
    exact changed _ (slot.bytes.get (8+j) (by omega)).1 (slot.disjoint (by omega) (by omega) (.inl (by omega)))
  · intro j hj bound
    change l.bodyEnd ≤ j at hj
    exact (changed _ (slot.bytes.get j bound).1
      (slot.disjoint bound (by omega) (.inr (by omega)))).trans (h.padding j hj bound)
  · intro a free count body
    refine (changed _ free ?_).trans (h.frame a free count body)
    unfold Outside at body ⊢
    by_cases pos : 0 < n
    · rw [slot.atNat (by omega)];omega
    · omega

theorem Reserved.keep (h : Reserved l m t sf) (slot : Slot l p sf valid)
    (changed : ∀ a, sf a → u a = t a) : Reserved l m u sf :=
  h.update slot (i:=16) (n:=0) (by decide) (by unfold Layout.bodyEnd;omega) (fun a x _ => changed a x)

end Quic.SendVN
