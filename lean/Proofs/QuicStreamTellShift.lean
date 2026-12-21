import Proofs.QuicStreamTellCounters

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

set_option maxHeartbeats 2000000

def ByteWrite (m t : Bytes) (v : Address) (value : UInt8) :=
  ∀ x : Address, t x.toNat = if x = v then value else m x.toNat

/-- Forward copying is valid even when the two ranges overlap. -/
structure Shift (b : Buffers) (q : Move) (n : Nat) : Prop where
  src : inside b.state q.src n
  dst : inside b.state q.dst n
  order : q.dst.toNat ≤ q.src.toNat
  small : n < 2^64

def compact (b : Buffers) (x : Segment) (n : Nat) : Move :=
  ⟨blockPtr b x+24,blockPtr b x+24+BitVec.ofNat 64 n⟩

def atByte (v : Address) (i : Nat) := v + BitVec.ofNat 64 i

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Move} {n i k : Nat}
    {slots : List (Nat × Address)} {x : Segment}

theorem BlockSpan.compact (span : BlockSpan b x) (g : Geometry p b)
    (lt : n < x.data.length) : Shift b (Registered.compact b x n) (x.data.length-n) := by
  have ok := span.valid g
  have sub := subvalid g.state ok
  have pos : 0 < x.data.length-n := by omega
  have dest := inside_offset sub (d := 24) (w := x.data.length) (by dsimp;omega) (by omega)
  have src := subvalid sub dest
  have addr := offset_nat src (d := n) (w := x.data.length-n) (by dsimp;omega) pos
  refine ⟨subinside ok (subinside dest (inside_offset src (d := n) (by dsimp;omega) pos)),
    subinside ok (inside_offset sub (d := 24) (by dsimp;omega) pos),?_,?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq addr.symm)
  · have := span.fits
    have := g.extent
    omega

theorem Shift.read (z : Shift b q n) (g : Geometry p b) (hit : i < n) :
    inside b.state (atByte q.src i) 1 :=
  subinside z.src (inside_offset (subvalid g.state z.src) hit (by decide))

theorem Shift.write (z : Shift b q n) (g : Geometry p b) (hit : i < n) :
    inside b.state (atByte q.dst i) 1 :=
  subinside z.dst (inside_offset (subvalid g.state z.dst) hit (by decide))

theorem atByte_succ (v : Address) (i : Nat) : atByte v i + 1 = atByte v (i+1) := by
  rw [atByte,atByte,BitVec.add_assoc,BitVec.ofNat_add];rfl

theorem Shift.zero (z : Shift b q n) (endAt : i+k = n) :
    BitVec.ofNat 64 k = 0 ↔ k = 0 := by
  have := z.small
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem decrease (k : Nat) : BitVec.ofNat 64 (k+1) - 1 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _

@[simp] theorem copiedZero (q : Move) (m : Bytes) : copiedBytes q 0 m = m := by
  funext i
  exact if_neg (by omega)

theorem Shift.step (z : Shift b q n) (g : Geometry p b) (hit : i < n)
    (bank : Installed p b (copiedBytes q i m) t slots)
    (store : ByteWrite t u (atByte q.dst i) (t (atByte q.src i).toNat)) :
    Installed p b (copiedBytes q (i+1) m) u slots := by
  have src : (atByte q.src i).toNat = q.src.toNat+i :=
    offset_nat (subvalid g.state z.src) (w := 1) hit (by decide)
  have dst : (atByte q.dst i).toNat = q.dst.toNat+i :=
    offset_nat (subvalid g.state z.dst) (w := 1) hit (by decide)
  have order := z.order
  have source := bank.state g _ (offset_in g.state z.src hit)
  change t (atByte q.src i).toNat = copiedBytes q i m (atByte q.src i).toNat at source
  rw [copiedBytes,src,if_neg (by omega)] at source
  refine ⟨?_,?_,bank.aligned⟩
  · intro v away
    rw [store]
    by_cases eq : v = atByte q.dst i
    · rw [if_pos eq,eq,dst,src,source,copiedBytes,if_pos (by omega),Nat.add_sub_cancel_left]
    · have ne : v.toNat ≠ q.dst.toNat+i := fun h => eq (BitVec.eq_of_toNat_eq (h.trans dst.symm))
      rw [if_neg eq,bank.outside v away,copiedBytes,copiedBytes]
      split <;> split <;> first | rfl | omega
  · intro d v h
    refine (sameWord g.scratch (bank.aligned _ _ h).1 ?_).trans (bank.value d v h)
    intro a ha
    rw [store,if_neg]
    intro eq
    subst a
    exact (List.pairwise_cons.mp g.apart).1 _ (by simp) _ (offset_in g.state z.dst hit)
      (submem (Geometry.scratchStack p b) ha)

end Quic.StreamTell.Registered
