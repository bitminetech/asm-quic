import Proofs.QuicStreamFrameFilling

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (submem subinside subvalid)
open Quic.StreamRead (address)

def partialField (q : Request) (fit : representable q) (j : Field) (i : Nat) :=
  beforeField q fit j ++ (j.encoded q fit).take i

def fieldSource (p : Profile) (b : Buffers) (j : Field) (i : Nat) : Address :=
  Vput.wireAddress (j.out p b) i

def fieldDest (b : Buffers) (fit : representable b.q) (j : Field) (i : Nat) : Address :=
  address b.cursor (partialField b.q fit j i).length

variable {p : Profile} {b : Buffers} {fit : representable b.q}
    {q : Request} {h : representable q} {j : Field} {i n : Nat}
    {m t u : Bytes} {saved slots : List (Nat × Address)}

theorem Field.positive (j : Field) (q : Request) (h : representable q) :
    0 < (j.encoded q h).length := by
  rw [j.length,Vlen.width_cases]
  repeat first | decide | split

theorem partialStart (q : Request) (h : representable q) (j : Field) :
    partialField q h j 0 = beforeField q h j := by simp [partialField]

theorem partialEnd (done : i = (j.encoded q h).length) :
    partialField q h j i = beforeField q h j ++ j.encoded q h := by simp [partialField,done]

theorem partialNext (hit : i < (j.encoded q h).length) :
    partialField q h j (i+1) = partialField q h j i ++ [(j.encoded q h)[i]] := by
  rw [partialField,partialField,List.take_succ_eq_append_getElem hit,List.append_assoc]

theorem sourceNext (p : Profile) (b : Buffers) (j : Field) (i : Nat) :
    fieldSource p b j i + 1 = fieldSource p b j (i+1) := by
  simp only [fieldSource,Vput.wireAddress,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem destNext (hit : i < (j.encoded b.q fit).length) :
    fieldDest b fit j i + 1 = fieldDest b fit j (i+1) := by
  rw [fieldDest,fieldDest,partialNext hit,List.length_append]
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem Geometry.fieldRead (g : Geometry p b) (hit : i < (j.encoded b.q fit).length) :
    inside (b.stack p) (fieldSource p b j i) 1 := by
  have bound := j.small b.q fit
  exact subinside (j.outStack g) (inside_offset (j.outValid g) (d := 8+i) (w := 1)
    (by change 8+i+1 ≤ 16;omega) (by decide))

theorem partialSpace (hit : i < (j.encoded q h).length) :
    (partialField q h j i).length + 1 ≤ overhead q h := by
  have room := fieldSpace q h j
  rw [partialField,List.length_append,List.length_take]
  omega

theorem Geometry.fieldWrite (g : Geometry p b) (reach : reachesReader b.q fit)
    (hit : i < (j.encoded b.q fit).length) : inside b.wire (fieldDest b fit j i) 1 :=
  g.wireByte reach (partialSpace hit)

theorem Filling.next (f : Filling p b fit m t saved slots (partialField b.q fit j i))
    (g : Geometry p b) (hit : i < (j.encoded b.q fit).length)
    (wrote : ByteWrite t u (fieldDest b fit j i) (t (fieldSource p b j i).toNat)) :
    Filling p b fit m u saved slots (partialField b.q fit j (i+1)) := by
  have read : t (fieldSource p b j i).toNat = (j.encoded b.q fit)[i] :=
    (f.field g j).wire i hit
  rw [partialNext hit,← read]
  exact f.append g (partialSpace hit) wrote.single

theorem stepRemaining (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem remainingZero (eq : i+n = (j.encoded q h).length) :
    BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  have bound := j.small q h
  constructor
  · intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · rintro rfl; rfl

end Quic.StreamFrame.Registered
