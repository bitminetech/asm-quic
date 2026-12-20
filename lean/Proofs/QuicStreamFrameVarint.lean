import Expected.QuicStreamFrameVarint
import Proofs.QuicStreamFrameGuards
import Proofs.QuicStreamFrameBranch
import Proofs.QuicVputReference

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)

namespace Field

def call : Field → Call
  | .streamID => .streamID
  | .streamOffset => .streamOffset

theorem bound (j : Field) (q : Request) (h : representable q) : (j.number q).toNat < 2^62 := by
  cases j
  · exact q.idBound
  · change q.offset.toNat < 2^62
    unfold representable at h
    omega

def encoded (j : Field) (q : Request) (h : representable q) :=
  Vput.encode (j.number q) (j.bound q h)

theorem length (j : Field) (q : Request) (h : representable q) :
    (j.encoded q h).length = Vlen.width (j.number q) (j.bound q h) := by
  rw [encoded,Vput.encode_loopBytes,Vput.loopBytes_length,Vput.width_eq]

theorem width (j : Field) (q : Request) (h : representable q) :
    Vput.widthClass (j.number q).toBitVec = (j.encoded q h).length := by
  rw [j.length,Vput.width_eq]

theorem small (j : Field) (q : Request) (h : representable q) :
    (j.encoded q h).length ≤ 8 := by
  rw [j.length,Vlen.width_cases]
  repeat first | decide | split

theorem success (j : Field) (q : Request) (h : representable q) {u c : Address}
    (num : u = (j.number q).toBitVec) (available : c = 8) (lt : u.toNat < 2^62) :
    Vput.result (UInt64.ofBitVec u) (UInt64.ofBitVec c) lt = .ok (j.encoded q h) := by
  subst u c
  have enough := j.small q h
  rw [j.length] at enough
  rw [Vput.result]
  split
  · rename_i short; exact (Nat.not_lt.mpr enough short).elim
  · rfl

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem target (j : Field) (placed : Located l calls b) :
    b.child .varint = (calls (j.site p)).actualEntry := by
  cases j
  · exact Call.streamID.target placed
  · exact Call.streamOffset.target placed

theorem present (p : Profile) : used p .varint := Call.streamID.present p

theorem indexRange (j : Field) : 8 ≤ j.index ∧ j.index+16 ≤ 40 ∧ j.index%8 = 0 := by
  cases j <;> decide

variable (j : Field) (g : Geometry p b)
include g

theorem inputHit :
    inside b.slot (j.input b) 8 ∨ inside b.args (j.input b) 8 := by
  cases j
  · exact .inl (inside_offset g.slot (d := 32) (by change 32+8 ≤ 352;decide) (by decide))
  · exact .inr g.firstArg

theorem inputValid : (j.input b).toNat+8 ≤ 2^64 := by
  rcases j.inputHit g with v|v
  · exact subvalid g.slot v
  · exact subvalid g.args v

theorem inputAlign : (j.input b).toNat % 8 = 0 := by
  cases j
  · have eq : (b.stream+32).toNat = b.stream.toNat+32 :=
      offset_nat g.slot (d := 32) (w := 8) (by change 32+8 ≤ 352;decide) (by decide)
    rw [input,eq,Nat.add_mod,g.aligned _ (by simp)]
  · exact g.aligned b.request (by simp)

theorem capInside : inside (b.stack p) (cap p b) 8 := g.localInside (off := 0) (by decide) (by decide)
theorem capValid : (cap p b).toNat+8 ≤ 2^64 := subvalid g.stack (capInside g)
theorem capAlign : (cap p b).toNat%8 = 0 := g.localAlign (off := 0) (by decide) (by decide)
theorem capNat : (cap p b).toNat = (b.fp p).toNat + bodyStart p :=
  offset_nat g.frameValid (w := 8) (d := bodyStart p) (by change bodyStart p + 8 ≤ frame p;cases p <;> decide) (by decide)

theorem outArea : inside (b.scratch p) (j.out p b) 16 :=
  g.frameWord (off := bodyStart p+j.index) (by cases j <;> cases p <;> decide) (by decide)

theorem outValid : (j.area p b).Valid := subvalid g.scratch (j.outArea g)

theorem outNat : (j.out p b).toNat = (b.fp p).toNat + (bodyStart p + j.index) :=
  offset_nat g.frameValid (w := 16) (d := bodyStart p+j.index)
    (by change bodyStart p+j.index+16 ≤ frame p;cases j <;> cases p <;> decide) (by decide)

theorem outAlign : (j.out p b).toNat % 8 = 0 :=
  g.localAlign (off := j.index) (by cases j <;> decide) j.indexRange.2.2

theorem capApart : (Region.mk (cap p b) 8).Disjoint (j.area p b) := by
  intro v h k
  have := j.indexRange
  simp only [Region.Contains,area,capNat g,j.outNat g] at h k
  omega

theorem inputValue {slots : List (Nat × Address)} {m t : Bytes} {prior : Word}
    (bank : Installed p b m t slots) (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    wordAt t (j.input b) = (j.number b.q).toBitVec := by
  have fieldsEq : prior (j.input b) = (j.number b.q).toBitVec := by
    cases j
    · exact fields.id
    · exact fields.offset
  rw [← fieldsEq,source _ (j.inputValid g)]
  rcases j.inputHit g with hit|hit
  · exact sameWord g.slot hit (fun _ => bank.input g (by simp [Buffers.inputs]))
  · exact sameWord g.args hit (fun _ => bank.input g (by simp [Buffers.inputs]))

end Field

end Quic.StreamFrame.Registered
