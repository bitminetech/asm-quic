import Proofs.QuicShellBindLocal
import Proofs.QuicShellBindDraft
import Proofs.QuicShellBindSupply

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.ShellBind (Input Replies localByte)
open Quic.ShellSockaddr (Within OS)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key} {s t u : Reader} {w : Input} {env : Replies} {fd : Word}
  {i d n : Nat} {idx : Option Nat}

def rowBase (w : Input) := 16 + 40*w.sockets.length

structure Change (p : Key) (t u : Reader) (d n : Nat) : Prop where
  bytes : ∀ j, j < 176 → j < d ∨ d+n ≤ j → u.byteAt (plus p.arg j) = t.byteAt (plus p.arg j)
  words : ∀ j, j+8 ≤ 176 → j+8 ≤ d ∨ d+n ≤ j → u.word (plus p.arg j) = t.word (plus p.arg j)

structure Row (p : Key) (s t : Reader) (w : Input) (fd : Word) : Prop where
  room : w.sockets.length < 4
  count : t.word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length)
  handle : t.word (plus p.arg (rowBase w)) = some fd
  other : ∀ i, i < 176 → i < rowBase w ∨ rowBase w+40 ≤ i →
    t.byteAt (plus p.arg i) = s.byteAt (plus p.arg i)

structure Recorded (p : Key) (s t : Reader) (w : Input) (env : Replies) (fd : Word) : Prop
    extends Row p s t w fd where
  address : ∀ i : Fin 32, t.byteAt (plus p.arg (rowBase w+8+i.val)) = localByte w env i.val

structure IndexedRow (p : Key) (s t : Reader) (w : Input) (env : Replies) (fd : Word) : Prop
    extends Recorded p s t w env fd where
  index : t.word p.list = some (BitVec.ofNat 64 w.sockets.length)

structure Committed (p : Key) (s t : Reader) (w : Input) (env : Replies) (fd : Word) : Prop where
  room : w.sockets.length < 4
  index : t.word p.list = some (BitVec.ofNat 64 w.sockets.length)
  count : t.word (p.arg+8) = some (BitVec.ofNat 64 (w.sockets.length+1))
  handle : t.word (plus p.arg (rowBase w)) = some fd
  address : ∀ i : Fin 32, t.byteAt (plus p.arg (rowBase w+8+i.val)) = localByte w env i.val
  other : ∀ i, i < 176 → i < 8 ∨ 16 ≤ i → i < rowBase w ∨ rowBase w+40 ≤ i →
    t.byteAt (plus p.arg i) = s.byteAt (plus p.arg i)

theorem rowBounds (room : w.sockets.length < 4) :
    16 ≤ rowBase w ∧ rowBase w + 40 ≤ 176 := by unfold rowBase;omega

theorem rowStart (g : Geometry .bind a p) (room : w.sockets.length < 4)
    (prior : ContextSame p s t) (change : Change p t u (rowBase w) 8)
    (count : t.word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length))
    (handle : u.word (plus p.arg (rowBase w)) = some fd) : Row p s u w fd := by
  have bounds := rowBounds room
  refine ⟨room,(change.words 8 (by decide) (.inl (by omega))).trans count,handle,?_⟩
  intro i hi sep
  exact (change.bytes i hi (by omega)).trans (prior _ (offset_in g.buffer
    (show HeapFree.Registered.inside (p.buffer .bind) p.arg 176 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi))

theorem Row.keep (h : Row p s t w fd) (change : Change p t u 0 0) : Row p s u w fd := by
  have bounds := rowBounds h.room
  exact ⟨h.room,(change.words 8 (by decide) (by decide)).trans h.count,
    (change.words _ (by omega) (by omega)).trans h.handle,
    fun i hi sep => (change.bytes i hi (by omega)).trans (h.other i hi sep)⟩

theorem Row.record (h : Row p s t w fd) (change : Change p t u (rowBase w+8) 32)
    (bytes : ∀ i : Fin 32, u.byteAt (plus (plus p.arg (rowBase w)+8) i.val) = localByte w env i.val) :
    Recorded p s u w env fd := by
  have bounds := rowBounds h.room
  refine ⟨⟨h.room,(change.words 8 (by decide) (by omega)).trans h.count,
    (change.words _ (by omega) (by omega)).trans h.handle,
    fun i hi sep => (change.bytes i hi (by omega)).trans (h.other i hi sep)⟩,?_⟩
  intro i
  rw [← Bind.plus_add _ _ i.val,← Bind.plus_add _ _ 8]
  exact bytes i

theorem Recorded.indexed (h : Recorded p s t w env fd) (change : Change p t u 0 0)
    (index : u.word p.list = some (BitVec.ofNat 64 w.sockets.length)) : IndexedRow p s u w env fd :=
  ⟨⟨h.toRow.keep change,fun i => (change.bytes _ (by have := rowBounds h.room;omega) (by omega)).trans
    (h.address i)⟩,index⟩

theorem IndexedRow.commit (h : IndexedRow p s t w env fd) (change : Change p t u 8 8)
    (index : u.word p.list = t.word p.list)
    (count : u.word (p.arg+8) = some (BitVec.ofNat 64 (w.sockets.length+1))) :
    Committed p s u w env fd := by
  have bounds := rowBounds h.room
  exact ⟨h.room,index.trans h.index,count,(change.words _ (by omega) (by omega)).trans h.handle,
    fun i => (change.bytes _ (by omega) (by omega)).trans (h.address i),
    fun i hi apart sep => (change.bytes i hi apart).trans (h.other i hi sep)⟩

theorem Committed.keep (h : Committed p s t w env fd) (change : Change p t u 0 0)
    (index : u.word p.list = t.word p.list) : Committed p s u w env fd := by
  have bounds := rowBounds h.room
  exact ⟨h.room,index.trans h.index,(change.words 8 (by decide) (by decide)).trans h.count,
    (change.words _ (by omega) (by omega)).trans h.handle,
    fun i => (change.bytes _ (by omega) (by omega)).trans (h.address i),
    fun i hi apart sep => (change.bytes i hi (by omega)).trans (h.other i hi apart sep)⟩

theorem Committed.finish (h : Committed p s t w env fd)
    (bytes : ∀ i : Fin 32, t.byteAt (plus (p.list+8) i.val) = localByte w env i.val) (os : OS) :
    Published p s t (ShellBind.finish os w env (.bound fd)) := by
  refine ⟨⟨fd,?_,h.count,h.handle,?_,?_⟩,h.index,bytes⟩
  · change (w.sockets ++ [fd])[w.sockets.length]? = some fd
    simp
  · intro i
    change t.byteAt (plus p.arg (rowBase w) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i.val) = _
    rw [Bind.plus_add,Bind.plus_add]
    exact h.address i
  · intro v hv hc hr
    change p.arg.toNat ≤ v.toNat ∧ v.toNat < p.arg.toNat+176 at hv
    let j := v.toNat-p.arg.toNat
    have small : j < 176 := by unfold j;omega
    have eq : v = plus p.arg j := by
      apply BitVec.eq_of_toNat_eq
      rw [plus,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
      have : p.arg.toNat + j = v.toNat := by unfold j;omega
      rw [this,Nat.mod_eq_of_lt v.isLt]
    rw [eq]
    apply h.other _ small
    · apply Classical.byContradiction
      intro bad
      apply hc
      refine ⟨j-8,by omega,?_⟩
      change v = plus p.arg 8 + BitVec.ofNat 64 (j-8)
      rw [eq,Bind.plus_add,show 8+(j-8) = j by omega]
    · apply Classical.byContradiction
      intro bad
      apply hr
      refine ⟨j-rowBase w,by omega,?_⟩
      change v = plus p.arg (rowBase w) + BitVec.ofNat 64 (j-rowBase w)
      rw [eq,Bind.plus_add,show rowBase w+(j-rowBase w) = j by omega]

end Quic.ShellUDP.Bind
