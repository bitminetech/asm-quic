import Proofs.QuicAppFramesPutSlots

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.StreamFree.Registered (submem subinside subvalid)
open Quic.StreamRead (address)

open Quic.StreamFrame.Registered (ByteWrite Placed)

def fieldSource (p : Profile) (b : Buffers) (j : Field) (i : Nat) : Address :=
  Vput.wireAddress (Field.out p b) i

def fieldDest (b : Buffers) (start : Nat) (i : Nat) : Address :=
  b.atByte (start+i)

variable {p : Profile} {b : Buffers} {start : Nat}
    {q : Request} {j : Field} {i n : Nat} {m t u : Bytes}

theorem Field.positive (j : Field) (q : Request) :
    0 < (j.encoded q).length := by
  rw [j.length,Vlen.width_cases]
  repeat first | decide | split

theorem sourceNext (p : Profile) (b : Buffers) (j : Field) (i : Nat) :
    fieldSource p b j i + 1 = fieldSource p b j (i+1) := by
  simp only [fieldSource,Vput.wireAddress,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem destNext (b : Buffers) (start i : Nat) :
    fieldDest b start i + 1 = fieldDest b start (i+1) :=
  atByte_next b _

theorem Geometry.fieldRead (g : Geometry p b) (hit : i < (j.encoded b.q).length) :
    inside (b.stack p) (fieldSource p b j i) 1 := by
  have bound := j.small b.q
  exact subinside (Field.outStack g) (inside_offset (Field.outValid g) (d := 8+i) (w := 1)
    (by change 8+i+1 ≤ 16;omega) (by decide))

theorem Geometry.fieldWrite (g : Geometry p b) (reach : start + (j.encoded b.q).length ≤ b.q.room)
    (hit : i < (j.encoded b.q).length) : inside b.wire (fieldDest b start i) 1 :=
  g.wireByte (by omega)

structure Copying (p : Profile) (b : Buffers) (start : Nat) (j : Field) (m t : Bytes) (i : Nat) : Prop where
  reach : start + (j.encoded b.q).length ≤ b.q.room
  value : Encoded p b j t
  placed : Placed m t (b.atByte start) ((j.encoded b.q).take i)

theorem Copying.beginCopy (value : Encoded p b j m)
    (reach : start + (j.encoded b.q).length ≤ b.q.room) : Copying p b start j m m 0 :=
  ⟨reach,value,Placed.nil _ _⟩

theorem Copying.finish (f : Copying p b start j m t i) (done : i = (j.encoded b.q).length) :
    Placed m t (b.atByte start) (j.encoded b.q) := by
  simpa [done] using f.placed

theorem Copying.next (f : Copying p b start j m t i)
    (g : Geometry p b) (hit : i < (j.encoded b.q).length)
    (wrote : ByteWrite t u (fieldDest b start i) (t (fieldSource p b j i).toNat)) :
    Copying p b start j m u (i+1) := by
  have reach := f.reach
  have read : t (fieldSource p b j i).toNat = (j.encoded b.q)[i] :=
    f.value.wire i hit
  rw [read] at wrote
  have put : Placed t u (b.atByte (start+i)) [(j.encoded b.q)[i]] := wrote.single
  refine ⟨reach,f.value.preserve g ?_,?_⟩
  · intro v live
    exact g.outsideWire (by simp;omega) put v
      (fun hx => g.wireStack v hx (submem (Field.outStack g) live))
  · rw [List.take_succ_eq_append_getElem hit]
    apply placedAppend g f.placed
    · rw [List.length_take,Nat.min_eq_left (by omega)]
      exact put
    · simp only [List.length_take,List.length_singleton];omega

theorem stepRemaining (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem remainingZero (eq : i+n = (j.encoded q).length) :
    BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  have bound := j.small q
  constructor
  · intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · rintro rfl; rfl

end Quic.AppFrames.Registered
