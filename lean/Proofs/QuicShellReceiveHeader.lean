import Proofs.QuicShellReceiveOutput

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.ShellReceive (Input Datagram)
variable {p : Key} {w : Input} {past : Prefix} {i off : Nat} {d : Datagram}
  {m t u v x y z : Reader} {fd : Word}

set_option maxHeartbeats 1500000

/-- Effects on the event list, including any byte subsequently used as payload. -/
structure Outside (p : Key) (start width : Nat) (t u : Reader) : Prop where
  words : ∀ j, j%8 = 0 → j+8 ≤ p.extent → j+8 ≤ start ∨ start+width ≤ j →
    u.word (plus p.list j) = t.word (plus p.list j)
  bytes : ∀ j, j < p.extent → j < start ∨ start+width ≤ j →
    u.byteAt (plus p.list j) = t.byteAt (plus p.list j)

structure Put (p : Key) (j : Nat) (value : Word) (t u : Reader) : Prop
    extends Outside p j 8 t u where
  stored : u.word (plus p.list j) = some value

structure Fields (p : Key) (i off : Nat) (d : Datagram) (t u v x y : Reader) : Prop where
  count : Put p (off+56) (BitVec.ofNat 64 d.payload.length) t u
  size : Put p off (BitVec.ofNat 64 d.size) u v
  kind : Put p (off+8) 1 v x
  id : Put p (off+16) (BitVec.ofNat 64 i) x y

theorem Fields.used (h : Fields p i off d t u v x y) (log : Journal p w past off m t) :
    y.word (p.list+16) = some (BitVec.ofNat 64 (off-w.offset)) := by
  have lo := log.minimum
  have fit := log.high
  exact (h.id.words 16 rfl (by omega) (by omega)).trans <|
    (h.kind.words 16 rfl (by omega) (by omega)).trans <|
    (h.size.words 16 rfl (by omega) (by omega)).trans <|
    (h.count.words 16 rfl (by omega) (by omega)).trans log.used

structure Pending (p : Key) (w : Input) (past : Prefix) (i off : Nat)
    (d : Datagram) (m t u : Reader) : Prop where
  log : Journal p w past off m t
  room : off+2112 ≤ p.extent
  kept : Kept p off t u
  used : u.word (p.list+16) = some (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size)
  size : u.word (plus p.list off) = some (BitVec.ofNat 64 d.size)
  kind : u.word (plus p.list (off+8)) = some 1
  id : u.word (plus p.list (off+16)) = some (BitVec.ofNat 64 i)
  count : u.word (plus p.list (off+56)) = some (BitVec.ofNat 64 d.payload.length)
  payload : ∀ j (hj : j < d.payload.length), u.byteAt (plus p.list (off+64+j)) = d.payload[j]

theorem Fields.update (h : Fields p i off d t u v x y) (log : Journal p w past off m t)
    (room : off+2112 ≤ p.extent)
    (data : ∀ j (hj : j < d.payload.length), t.byteAt (plus (plus p.list off+64) j) = d.payload[j])
    (last : Put p 16 (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) y z) :
    Pending p w past i off d m t z := by
  have lo := log.minimum
  have al := log.align
  refine ⟨log,room,⟨?_,?_⟩,last.stored,?_,?_,?_,?_,?_⟩
  · intro j a b c
    rw [last.words j a (by omega) (by omega),h.id.words j a (by omega) (by omega),
        h.kind.words j a (by omega) (by omega),h.size.words j a (by omega) (by omega),
        h.count.words j a (by omega) (by omega)]
  · intro j a b
    rw [last.bytes j (by omega) (by omega),h.id.bytes j (by omega) (by omega),
        h.kind.bytes j (by omega) (by omega),h.size.bytes j (by omega) (by omega),
        h.count.bytes j (by omega) (by omega)]
  · rw [last.words off al (by omega) (by omega),h.id.words off al (by omega) (by omega),
        h.kind.words off al (by omega) (by omega),h.size.stored]
  · rw [last.words (off+8) (by omega) (by omega) (by omega),
        h.id.words (off+8) (by omega) (by omega) (by omega),h.kind.stored]
  · rw [last.words (off+16) (by omega) (by omega) (by omega),h.id.stored]
  · rw [last.words (off+56) (by omega) (by omega) (by omega),
        h.id.words (off+56) (by omega) (by omega) (by omega),
        h.kind.words (off+56) (by omega) (by omega) (by omega),
        h.size.words (off+56) (by omega) (by omega) (by omega),h.count.stored]
  · intro j hj
    have := d.fits
    have eq := data j hj
    change t.byteAt (plus (plus p.list off+BitVec.ofNat 64 64) j) = _ at eq
    rw [plus_add,show plus (plus p.list (off+64)) j = _ from plus_add p.list (off+64) j] at eq
    rw [last.bytes (off+64+j) (by omega) (by omega),h.id.bytes (off+64+j) (by omega) (by omega),
        h.kind.bytes (off+64+j) (by omega) (by omega),h.size.bytes (off+64+j) (by omega) (by omega),
        h.count.bytes (off+64+j) (by omega) (by omega),eq]

theorem Pending.finish (h : Pending p w past i off d m t u)
    (same : Outside p (off+24) 32 u v)
    (peer : ∀ j : Fin 32, v.byteAt (plus (plus p.list off+24) j.val) = d.peer j.val) :
    Journal p w (extended past i off fd (.received d)) (off+d.size) m v := by
  have al := h.log.align
  have lo := h.log.minimum
  have room := h.room
  refine h.log.success ⟨?_,?_⟩ room ((same.words 16 rfl (by omega) (by omega)).trans h.used)
    ⟨(same.words off al (by omega) (by omega)).trans h.size,?_,?_,?_,peer,?_⟩
  · intro j a b c
    exact (same.words j a (by omega) (by omega)).trans (h.kept.words j a b c)
  · intro j a b
    exact (same.bytes j (by omega) (by omega)).trans (h.kept.bytes j a b)
  · change v.word (plus p.list off+BitVec.ofNat 64 8) = _
    rw [plus_add,same.words (off+8) (by omega) (by omega) (by omega),h.kind]
  · change v.word (plus p.list off+BitVec.ofNat 64 16) = _
    rw [plus_add,same.words (off+16) (by omega) (by omega) (by omega),h.id]
  · change v.word (plus p.list off+BitVec.ofNat 64 56) = _
    rw [plus_add,same.words (off+56) (by omega) (by omega) (by omega),h.count]
  · intro j hj
    have := d.fits
    change v.byteAt (plus (plus p.list off+BitVec.ofNat 64 64) j) = _
    rw [plus_add,show plus (plus p.list (off+64)) j = _ from plus_add p.list (off+64) j,
      same.bytes (off+64+j) (by omega) (by omega),h.payload j hj]

end Quic.ShellUDP.Receive
