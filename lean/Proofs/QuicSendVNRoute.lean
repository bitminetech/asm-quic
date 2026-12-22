import Proofs.QuicSendVNAlign

namespace Quic.SendVN
open Quic.Baseline

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop}
variable {rd wr : Words} {m t u : View} {i j k n : Nat}

def Routed (l : Layout) (p : Pointers) (m t : View) :=
  collect t (offset l.slot 16) 40 = collect m (p.event+16) 40

theorem Slot.agree (h : Slot l p sf valid) (lim : i+j ≤ l.size)
    (same : ∀ a, sf a → u a = t a) :
    collect u (offset l.slot i) j = collect t (offset l.slot i) j := by
  apply transferred
  intro r hr
  rw [plus]
  exact same _ (h.bytes.get _ (by omega)).1

theorem Slot.unchanged (h : Slot l p sf valid) (lim : i+j ≤ l.size)
    (fit : k+n ≤ l.size) (apart : i+j ≤ k ∨ k+n ≤ i)
    (same : Changed sf (offset l.slot k) n t u) :
    collect u (offset l.slot i) j = collect t (offset l.slot i) j := by
  apply transferred
  intro r hr
  rw [plus]
  exact same _ (h.bytes.get _ (by omega)).1 (h.disjoint (by omega) fit (by omega))

theorem routeBytes (h : Slot l p sf valid)
    (initial : LittleEndian rd m) (endian : LittleEndian wr t)
    (socket : wr (l.slot+16) = rd (p.event+16))
    (copy : collect u (offset l.slot 24) 32 = collect m (p.event+24) 32)
    (same : Changed sf (offset l.slot 24) 32 t u) : Routed l p m u := by
  have := h.low
  unfold Routed
  rw [join u _ 8 32,join m _ 8 32,h.unchanged (by omega) (by omega) (.inl (by decide)) same,
    eight endian,eight initial,plus]
  change Quic.Random.little (wr (l.slot+16)) ++ collect u (offset l.slot 24) 32 =
    Quic.Random.little (rd (p.event+16)) ++ collect m (p.event+16+8) 32
  rw [socket,copy,BitVec.add_assoc];rfl

structure Prefix (l : Layout) (p : Pointers) (m t : View) : Prop where
  route : Routed l p m t
  size : collect t (offset l.slot 56) 8 = word (packetSize l.d l.s)

theorem Prefix.keep (h : Prefix l p m t) (slot : Slot l p sf valid) (same : ∀ a, sf a → u a = t a) :
    Prefix l p m u := by
  have := slot.low
  exact ⟨(slot.agree (by omega) same).trans h.route,(slot.agree (by omega) same).trans h.size⟩

theorem Prefix.update (h : Prefix l p m t) (slot : Slot l p sf valid)
    (lo : 64 ≤ k) (hi : k+n ≤ l.size) (same : Changed sf (offset l.slot k) n t u) :
    Prefix l p m u := by
  have := slot.low
  exact ⟨(slot.unchanged (by omega) hi (.inl (by omega)) same).trans h.route,
    (slot.unchanged (by omega) hi (.inl (by omega)) same).trans h.size⟩

end Quic.SendVN
