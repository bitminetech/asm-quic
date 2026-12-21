import Expected.QuicPacketBuildVarint
import Proofs.QuicPacketBuildNested
import Proofs.QuicPacketBuildRetry
import Proofs.QuicPacketBuildBranch
import Proofs.QuicVputReference

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)

namespace Geometry
variable {p : Profile} {b : Buffers} (g : Geometry p b)
include g

theorem localFit {off : Nat} (fit : off + 8 ≤ 40) :
    (localPtr p b off).toNat = (b.fp p).toNat + (bodyStart p + off) :=
  offset_nat g.frameValid (w := 8) (by cases p <;> simp [bodyStart,frame] <;> omega) (by decide)

theorem localInside {off n : Nat} (fit : off + n ≤ 40) (pos : 0 < n) :
    inside (b.stack p) (localPtr p b off) n :=
  subinside (scratchStack p b)
    (g.frameWord (off := bodyStart p + off) (by cases p <;> simp [bodyStart,frame] <;> omega) pos)

theorem localAlign {off : Nat} (fit : off + 8 ≤ 40) (al : off % 8 = 0) :
    (localPtr p b off).toNat % 8 = 0 := by
  rw [g.localFit fit]
  have := g.fp_aligned
  have : bodyStart p % 8 = 0 := by cases p <;> decide
  omega

end Geometry

namespace VarField

def call (_ : VarField) : Call := .varint

theorem bound (j : VarField) (q : Buffers) : (j.number q).toNat < 2^62 := by
  change min (retryCount q) 1161 % 2^64 < 2^62
  omega

theorem exactNumber (ok : retryCount b ≤ retryBudget b) :
    number .retry b = UInt64.ofNat (retryCount b) := by
  have small : retryCount b ≤ 1161 := by unfold retryBudget at ok;omega
  exact congrArg UInt64.ofNat (Nat.min_eq_left small)

def encoded (j : VarField) (q : Buffers) :=
  Vput.encode (j.number q) (j.bound q)

theorem length (j : VarField) (q : Buffers) :
    (j.encoded q).length = Vlen.width (j.number q) (j.bound q) := by
  rw [encoded,Vput.encode_loopBytes,Vput.loopBytes_length,Vput.width_eq]

theorem width (j : VarField) (q : Buffers) :
    Vput.widthClass (j.number q).toBitVec = (j.encoded q).length := by
  rw [j.length,Vput.width_eq]

theorem small (j : VarField) (q : Buffers) :
    (j.encoded q).length ≤ 8 := by
  rw [j.length,Vlen.width_cases]
  repeat first | decide | split

theorem success (j : VarField) (q : Buffers) {u c : Address}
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

theorem target (j : VarField) (placed : Located l calls b) :
    b.child .varint = (calls (j.site p)).actualEntry := by
  exact Call.varint.target placed

theorem present (p : Profile) : used p .varint := Call.varint.present p

theorem callKind (k : VarField) : k.call.kind = .varint := by cases k <;> rfl
theorem callSite (k : VarField) (p : Profile) : k.call.index p = k.site p := by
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

end VarField
end Quic.PacketBuild.Registered
