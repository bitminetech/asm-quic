import Expected.QuicStreamOutVarint
import Proofs.QuicStreamOutGateProtect
import Proofs.QuicStreamOutBranch
import Proofs.QuicVputReference

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)

namespace Field

def call : Field → Call
  | .resetID => .resetID
  | .resetCode => .resetCode
  | .resetFinal => .resetFinal
  | .stopID => .stopID
  | .stopCode => .stopCode
  | .creditID => .creditID
  | .creditValue => .creditValue

theorem bound (j : Field) (q : Source) : (j.number q).toNat < 2^62 := by
  cases j
  · exact q.idBound
  · exact q.codeBound
  · exact q.sentBound
  · exact q.idBound
  · exact q.codeBound
  · exact q.idBound
  · exact q.rxBound

def encoded (j : Field) (q : Source) :=
  Vput.encode (j.number q) (j.bound q)

theorem length (j : Field) (q : Source) :
    (j.encoded q).length = Vlen.width (j.number q) (j.bound q) := by
  rw [encoded,Vput.encode_loopBytes,Vput.loopBytes_length,Vput.width_eq]

theorem width (j : Field) (q : Source) :
    Vput.widthClass (j.number q).toBitVec = (j.encoded q).length := by
  rw [j.length,Vput.width_eq]

theorem small (j : Field) (q : Source) :
    (j.encoded q).length ≤ 8 := by
  rw [j.length,Vlen.width_cases]
  repeat first | decide | split

theorem success (j : Field) (q : Source) {u c : Address}
    (num : u = (j.number q).toBitVec) (available : c = 8) (lt : u.toNat < 2^62) :
    Vput.result (UInt64.ofBitVec u) (UInt64.ofBitVec c) lt = .ok (j.encoded q) := by
  subst u c
  have enough := j.small q
  rw [j.length] at enough
  rw [Vput.result]
  split
  · rename_i short; exact (Nat.not_lt.mpr enough short).elim
  · rfl

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem target (j : Field) (placed : Located l calls b) :
    b.child .varint = (calls (j.site p)).actualEntry := by
  cases j
  · exact Call.resetID.target placed
  · exact Call.resetCode.target placed
  · exact Call.resetFinal.target placed
  · exact Call.stopID.target placed
  · exact Call.stopCode.target placed
  · exact Call.creditID.target placed
  · exact Call.creditValue.target placed

theorem present (p : Profile) : used p .varint := Call.resetID.present p

theorem callKind (k : Field) : k.call.kind = .varint := by cases k <;> rfl
theorem callSite (k : Field) (p : Profile) : k.call.index p = k.site p := by
  cases k <;> rfl

variable (g : Geometry p b)
include g

theorem inputHit : inside (b.stack p) (input p b) 8 :=
  g.localInside (off := 0) (by decide) (by decide)

theorem inputValid : (input p b).toNat+8 ≤ 2^64 := subvalid g.stack (inputHit g)
theorem inputAlign : (input p b).toNat%8 = 0 := g.localAlign (off := 0) (by decide) (by decide)
theorem inputNat : (input p b).toNat = (b.fp p).toNat + (bodyStart p + 0) :=
  g.localFit (off := 0) (by decide)

theorem capInside : inside (b.stack p) (cap p b) 8 := g.localInside (off := 8) (by decide) (by decide)
theorem capValid : (cap p b).toNat+8 ≤ 2^64 := subvalid g.stack (capInside g)
theorem capAlign : (cap p b).toNat%8 = 0 := g.localAlign (off := 8) (by decide) (by decide)
theorem capNat : (cap p b).toNat = (b.fp p).toNat + (bodyStart p + 8) :=
  g.localFit (off := 8) (by decide)

theorem outArea : inside (b.scratch p) (out p b) 16 :=
  g.frameWord (off := bodyStart p+16) (by cases p <;> decide) (by decide)

theorem outValid : (area p b).Valid := subvalid g.scratch (outArea g)

theorem outNat : (out p b).toNat = (b.fp p).toNat + (bodyStart p + 16) :=
  g.localFit (off := 16) (by decide)

theorem outAlign : (out p b).toNat % 8 = 0 :=
  g.localAlign (off := 16) (by decide) (by decide)

theorem capApart : (Region.mk (cap p b) 8).Disjoint (area p b) := by
  intro v h k
  simp only [Region.Contains,area,capNat g,outNat g] at h k
  omega

end Field
end Quic.StreamOut.Registered
