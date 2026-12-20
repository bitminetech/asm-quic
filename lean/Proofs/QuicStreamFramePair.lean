import Proofs.QuicStreamFrameCopy

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside)
open Quic.StreamRead (address)

def pairPtr (b : Buffers) (fit : representable b.q) :=
  address b.cursor (beforePair b.q fit).length

variable {p : Profile} {b : Buffers} {fit : representable b.q}
    {m s t u : Bytes} {saved slots : List (Nat × Address)}

theorem Geometry.pairRange (g : Geometry p b) (reach : reachesReader b.q fit) :
    inside b.wire (pairPtr b fit) 1 ∧ inside b.wire (pairPtr b fit+1) 1 := by
  have size := pairSpace b.q fit
  have more : pairPtr b fit+1 = address b.cursor ((beforePair b.q fit).length+1) :=
    address_add _ _ _
  rw [more]
  exact ⟨g.wireByte reach (by omega),g.wireByte reach (by omega)⟩

theorem Geometry.pairRead (g : Geometry p b) :
    inside (b.stack p) (localPtr p b 48) 1 ∧ inside (b.stack p) (localPtr p b 48+1) 1 := by
  have slot := g.localInside (off := 48) (n := 8) (by decide) (by decide)
  exact ⟨g.localInside (by decide) (by decide),
    subinside slot (inside_offset (lengthValid g) (d := 1) (w := 1) (by change 1+1 ≤ 8;decide) (by decide))⟩

theorem Filling.finish (h : Filling p b fit m s saved slots (beforePair b.q fit))
    (g : Geometry p b)
    (first : ByteWrite s t (pairPtr b fit) (s (localPtr p b 48).toNat))
    (last : ByteWrite t u (pairPtr b fit+1) (t (localPtr p b 48+1).toNat)) :
    Filling p b fit m u saved slots (headerBytes b.q fit) := by
  have disjoint : localPtr p b 48 + 1 ≠ pairPtr b fit := by
    intro eq
    have left := offset_in g.stack g.pairRead.2 (d := 0) (by decide)
    have right := offset_in g.wire (g.pairRange h.reach).1 (d := 0) (by decide)
    simp at left right
    erw [eq] at left
    exact g.wireStack _ right left
  have hi : t (localPtr p b 48+1).toNat = s (localPtr p b 48+1).toNat := by
    rw [first,if_neg disjoint]
  rw [hi] at last
  have size := pairSpace b.q fit
  have room := (g.cursorSite h.reach).2
  have ptr : (pairPtr b fit).toNat = b.cursor.toNat + (beforePair b.q fit).length := by
    rw [pairPtr,address,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have both := first.single.append last.single (by
    change (pairPtr b fit).toNat+(1+1) ≤ 2^64
    omega)
  have pair := h.pair g
  unfold LengthPair at pair
  rw [headerParts,← pair]
  exact h.append g (Nat.le_of_eq size) both

end Quic.StreamFrame.Registered
