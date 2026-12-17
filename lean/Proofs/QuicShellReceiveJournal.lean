import Proofs.QuicShellReceiveFlow

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.ShellReceive (Input Attempt Datagram Reply)
variable {a : Profile} {p : Key} {w : Input} {m t u : Reader} {past : Prefix}
  {i off : Nat} {fd : Word} {d : Datagram}

theorem plus_add (v : Address) (i j : Nat) :
    plus v i + BitVec.ofNat 64 j = plus v (i+j) := by
  simp only [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem cursorNat (g : Geometry .receive a p) (fit : off ≤ p.extent) :
    (plus p.list off).toNat = p.list.toNat + off := by
  have lim := g.endPtr
  unfold plus
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

structure Journal (p : Key) (w : Input) (past : Prefix) (off : Nat) (m t : Reader) : Prop where
  low : 24 ≤ w.offset
  priorEnd : w.offset+w.used ≤ off
  high : off ≤ p.extent
  align : off%8 = 0
  header : t.word p.list = some (BitVec.ofNat 64 p.extent)
  offset : t.word (p.list+8) = some (BitVec.ofNat 64 w.offset)
  used : t.word (p.list+16) = some (BitVec.ofNat 64 (off-w.offset))
  prior : ∀ j, 24 ≤ j → j < w.offset+w.used → t.byteAt (plus p.list j) = m.byteAt (plus p.list j)
  events : Appended t p past
  bounds : ∀ x ∈ past, ∀ y, x.reply = .received y → 24 ≤ x.atByte ∧ x.atByte%8 = 0 ∧ x.atByte+y.size ≤ off

structure Kept (p : Key) (off : Nat) (t u : Reader) : Prop where
  words : ∀ j, j%8 = 0 → j+8 ≤ off → j ≠ 16 → u.word (plus p.list j) = t.word (plus p.list j)
  bytes : ∀ j, 24 ≤ j → j < off → u.byteAt (plus p.list j) = t.byteAt (plus p.list j)

theorem Journal.start (h : Inputs (platform a) m p w) :
    Journal p w [] (w.offset+w.used) m m := by
  obtain ⟨lo,oa,ua,fit⟩ := h.valid.2.2.2
  exact ⟨lo,Nat.le_refl _,fit,by omega,h.header,h.offset,by simpa using h.used,
    fun _ _ _ => rfl,by simp [Appended],by simp⟩

theorem Journal.failed (h : Journal p w past off m t) :
    Journal p w (extended past i off fd .error) off m t := by
  refine { h with events := ?_, bounds := ?_ }
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact h.events x hx y hy
    · obtain rfl := List.mem_singleton.mp hx
      cases hy
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact h.bounds x hx y hy
    · obtain rfl := List.mem_singleton.mp hx
      cases hy

theorem Journal.minimum (h : Journal p w past off m t) : 24 ≤ off :=
  Nat.le_trans h.low (Nat.le_trans (Nat.le_add_right _ _) h.priorEnd)

theorem Journal.advance {next : Nat} (h : Journal p w past off m t) (same : Kept p off t u)
    (ge : off ≤ next) (fit : next ≤ p.extent) (al : next%8 = 0)
    (count : u.word (p.list+16) = some (BitVec.ofNat 64 (next-w.offset))) :
    Journal p w past next m u := by
  have lo := h.minimum
  refine ⟨h.low,Nat.le_trans h.priorEnd ge,fit,al,?_,?_,count,?_,?_,?_⟩
  · have eq := same.words 0 rfl (by omega) (by decide)
    simpa [plus] using eq.trans (by simpa [plus] using h.header)
  · exact (same.words 8 rfl (by omega) (by decide)).trans h.offset
  · intro j a b
    exact (same.bytes j a (Nat.lt_of_lt_of_le b h.priorEnd)).trans (h.prior j a b)
  rotate_left
  ·
    intro x hx y hy
    obtain ⟨a,b,c⟩ := h.bounds x hx y hy
    exact ⟨a,b,Nat.le_trans c ge⟩
  intro x hx y hy
  obtain ⟨start,aligned,finish⟩ := h.bounds x hx y hy
  have v := h.events x hx y hy
  have sz : 64+y.payload.length ≤ y.size := by unfold Datagram.size;omega
  have eq : ∀ j, j%8 = 0 → j+8 ≤ 64 →
      u.word (plus p.list x.atByte + BitVec.ofNat 64 j) =
      t.word (plus p.list x.atByte + BitVec.ofNat 64 j) := by
    intro j al fit
    rw [plus_add]
    exact same.words _ (by omega) (by omega) (by omega)
  refine ⟨?_,(eq 8 rfl (by decide)).trans v.kind,(eq 16 rfl (by decide)).trans v.id,
    (eq 56 rfl (by decide)).trans v.count,?_,?_⟩
  · simpa using (eq 0 rfl (by decide)).trans (by simpa using v.size)
  · intro j
    rw [← v.peer j]
    have plus24 : plus p.list x.atByte + 24 = plus p.list (x.atByte+24) := plus_add _ _ 24
    rw [plus24]
    have eq : plus (plus p.list (x.atByte+24)) j.val = plus p.list (x.atByte+24+j.val) :=
      plus_add _ _ _
    rw [eq]
    exact same.bytes _ (by omega) (by omega)
  · intro j hj
    rw [← v.payload j hj]
    have plus64 : plus p.list x.atByte + 64 = plus p.list (x.atByte+64) := plus_add _ _ 64
    rw [plus64]
    have eq : plus (plus p.list (x.atByte+64)) j = plus p.list (x.atByte+64+j) := plus_add _ _ _
    rw [eq]
    exact same.bytes (x.atByte+64+j) (by omega) (by omega)

theorem Journal.keep (h : Journal p w past off m t) (same : Kept p off t u)
    (count : u.word (p.list+16) = t.word (p.list+16)) :
    Journal p w past off m u :=
  h.advance same (Nat.le_refl _) h.high h.align (count.trans h.used)

theorem Journal.success (h : Journal p w past off m t) (same : Kept p off t u)
    (room : off+2112 ≤ p.extent)
    (count : u.word (p.list+16) = some (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size))
    (data : Published u (plus p.list off) i d) :
    Journal p w (extended past i off fd (.received d)) (off+d.size) m u := by
  have fit : off+d.size ≤ p.extent := by have := d.fits;unfold Datagram.size;omega
  have al : (off+d.size)%8 = 0 := by have := h.align;unfold Datagram.size;omega
  have eq : off+d.size-w.offset = off-w.offset+d.size := by have := h.priorEnd;omega
  have next := h.advance same (Nat.le_add_right off _) fit al (by rw [eq,BitVec.ofNat_add];exact count)
  refine { next with events := ?_, bounds := ?_ }
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact next.events x hx y hy
    · obtain rfl := List.mem_singleton.mp hx
      cases hy
      exact data
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact next.bounds x hx y hy
    · obtain rfl := List.mem_singleton.mp hx
      cases hy
      exact ⟨h.minimum,h.align,Nat.le_refl _⟩

end Quic.ShellUDP.Receive
