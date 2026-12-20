import Proofs.QuicStreamFrameReaderPublic
import Proofs.QuicStreamFrameBounds

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamRead (address snapshot)

def ByteWrite (m t : Bytes) (v : Address) (x : UInt8) :=
  ∀ a : Address, t a.toNat = if a = v then x else m a.toNat

structure Placed (m t : Bytes) (base : Address) (xs : List UInt8) : Prop where
  data : ∀ i (hi : i < xs.length), t (address base i).toNat = xs[i]
  kept : ∀ v : Address, (v.toNat < base.toNat ∨ base.toNat + xs.length ≤ v.toNat) →
    t v.toNat = m v.toNat

variable {m t u : Bytes} {base : Address} {xs ys : List UInt8}
    {p : Profile} {b : Buffers} {fit : representable b.q} {i : Nat}

theorem address_add (v : Address) (i j : Nat) :
    address (address v i) j = address v (i+j) := by
  simp only [address,BitVec.add_assoc,BitVec.ofNat_add]

theorem Placed.nil (m : Bytes) (v : Address) : Placed m m v [] :=
  ⟨fun i hi => by simp at hi,fun _ _ => rfl⟩

theorem ByteWrite.single {x : UInt8} (h : ByteWrite m t base x) : Placed m t base [x] := by
  constructor
  · intro j hj
    have : j = 0 := by simpa using hj
    subst j
    rw [h];simp [address]
  · intro v away
    rw [h,if_neg]
    intro eq
    subst v
    simp at away;omega

theorem Placed.append (h : Placed m t base xs) (next : Placed t u (address base xs.length) ys)
    (valid : base.toNat + (xs.length + ys.length) ≤ 2^64) :
    Placed m u base (xs ++ ys) := by
  by_cases empty : ys = []
  · subst ys
    have eq (v : Address) := next.kept v (by simp;omega)
    rw [List.append_nil]
    exact ⟨fun j hj => (eq _).trans (h.data j hj),fun v hv => (eq _).trans (h.kept v hv)⟩
  have size : 0 < ys.length := List.length_pos_iff.mpr empty
  have addr (d : Nat) (hd : d ≤ xs.length) : (address base d).toNat = base.toNat+d := by
    rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro j hj
    rw [List.length_append] at hj
    by_cases early : j < xs.length
    · rw [List.getElem_append_left early,next.kept _ (.inl (by rw [addr j (Nat.le_of_lt early),addr _ (Nat.le_refl _)];omega))]
      exact h.data j early
    · have later : xs.length ≤ j := by omega
      rw [List.getElem_append_right later]
      have eq := next.data (j-xs.length) (by omega)
      rw [address_add,Nat.add_sub_of_le later] at eq
      exact eq
  · intro v away
    rw [List.length_append] at away
    exact (next.kept v (by rw [addr _ (Nat.le_refl _)];omega)).trans (h.kept v (by omega))

theorem Placed.view (h : Placed m t base xs) : snapshot (byteView t) base xs.length = xs := by
  apply List.ext_getElem
  · simp [snapshot]
  · intro j hj hi
    simp [snapshot,byteView,h.data j hi]

theorem Geometry.cursorSite (g : Geometry p b) (reach : reachesReader b.q fit) :
    b.cursor.toNat = b.output.toNat + b.q.start ∧ b.cursor.toNat + overhead b.q fit ≤ 2^64 := by
  have min := (overheadBound b.q fit).1
  have room := reach.2.2.1
  have same := g.cursor_nat (by omega)
  have bound : b.output.toNat + (b.q.start+b.q.room) ≤ 2^64 := g.wire
  exact ⟨same,by omega⟩

theorem wireAddress (b : Buffers) (i : Nat) :
    address b.cursor i = address b.output (b.q.start+i) :=
  address_add _ _ _

theorem Geometry.wireByte (g : Geometry p b) (reach : reachesReader b.q fit)
    (hi : i < overhead b.q fit) : inside b.wire (address b.cursor i) 1 := by
  rw [wireAddress]
  exact inside_offset g.wire (d := b.q.start+i) (w := 1)
    (by change _ ≤ b.q.start+b.q.room;have := reach.2.2.1;omega) (by decide)

theorem Placed.outside (h : Placed m t b.cursor xs) (g : Geometry p b)
    (reach : reachesReader b.q fit) (len : xs.length ≤ overhead b.q fit)
    (v : Address) (away : ¬ b.wire.Contains v) : t v.toNat = m v.toNat := by
  apply h.kept
  have := (g.cursorSite reach).1
  have := reach.2.2.1
  simp only [Region.Contains,Buffers.wire] at away
  omega

end Quic.StreamFrame.Registered
