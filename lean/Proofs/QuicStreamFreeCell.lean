import Proofs.QuicStreamFreeResult

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in)

variable {p : Buffers} {prof : Profile} {v base : Address} {values : List Address}
    {m mem : Bytes} {d : Nat}

structure Cell (prof : Profile) (p : Buffers) (v : Address) : Prop where
  read : inside (p.stackRead prof) v 8
  write : inside (p.stackWrite prof) v 8
  fit : v.toNat + 8 ≤ 2^64
  aligned : v.toNat % 8 = 0

theorem Geometry.cell (g : Geometry prof p) (align : p.sp.toNat % 8 = 0)
    (even : stackWritable prof % 8 = 0) (fit : d + 8 ≤ stackWritable prof) (step : d % 8 = 0) :
    Cell prof p (p.stackBase prof + BitVec.ofNat 64 d) := by
  have bound : d + 8 ≤ stackWritable prof + prof.stack := by omega
  have r := g.frameRead bound (by decide)
  refine ⟨r,g.frameWrite fit (by decide),subvalid g.stackValid r,?_⟩
  rw [g.frameAddress bound]
  have := g.stackNonWrapping
  omega

theorem Spill.store (s : Spill base values mem) (w : Address)
    (apart : ∀ i < values.length,
      v.toNat+8 ≤ (base + BitVec.ofNat 64 (8*i)).toNat ∨
      (base + BitVec.ofNat 64 (8*i)).toNat + 8 ≤ v.toNat) :
    Spill base values (written mem v w) :=
  s.keep fun i hi => wordPreserved _ _ _ _ (apart i hi)

theorem View.modify (h : View p mem m) (g : Geometry prof p) {u : Nat}
    (fit : d + 8 ≤ p.extent) (bound : u < 2^64) :
    Updated p mem (written mem (ptr p d) (BitVec.ofNat 64 u)) ((Write.mk d 8 u).apply m) := by
  refine ⟨h.word g fit bound, ?_⟩
  intro v away
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  exact fun hit => away (submem (g.state fit (by decide)) hit)

theorem wordWritten_nat {u : Nat} (h : u < 2^64) :
    readLE (written mem v (BitVec.ofNat 64 u)) v.toNat 8 = u := by
  have same := congrArg BitVec.toNat (wordWritten mem v (BitVec.ofNat 64 u))
  have small : readLE (written mem v (BitVec.ofNat 64 u)) v.toNat 8 < 2^64 :=
    StreamDropRx.readLE_bound _ _ _
  simp only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt h] at same
  exact same

theorem Geometry.write_byte (g : Geometry prof p) {n : Nat}
    (allowed : inside p.stateRegion v n ∨ inside (p.stackWrite prof) v n) {i : Nat} (lt : i < n) :
    mutableAt prof p (v + BitVec.ofNat 64 i) :=
  allowed.elim (fun x => .inl (offset_in g.stateValid x lt))
    (fun x => .inr (offset_in g.stackValidWrite x lt))

end Quic.StreamFree.Registered
