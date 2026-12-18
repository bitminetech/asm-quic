import Proofs.QuicCertExtsSeries

namespace Quic.CertExts.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)

structure Target where
  pos : Nat
  width : Nat
  stop : Nat
  count : Nat
  suffix : Address

def rowAt (p : Profile) (b : Buffers) (j : Nat) : Address :=
  b.slot p (96+4*j)

variable {p : Profile} {b : Buffers} {j n : Nat}

theorem rowNext (p : Profile) (b : Buffers) (j : Nat) :
    rowAt p b j + 4 = rowAt p b (j+1) := by
  unfold rowAt Buffers.slot
  rw [show 96+4*(j+1) = 96+4*j+4 by omega,BitVec.ofNat_add (96+4*j) 4,BitVec.add_assoc];rfl

theorem rowEq (p : Profile) (b : Buffers) (lt : j ≤ n) (cap : n ≤ 292) :
    rowAt p b j = rowAt p b n ↔ j = n := by
  unfold rowAt Buffers.slot
  constructor
  · intro h
    have eq : BitVec.ofNat 64 (96+4*j) = BitVec.ofNat 64 (96+4*n) := by bv_omega
    have := (natWord (by omega : 96+4*j < 2^64) (by omega : 96+4*n < 2^64)).mp eq
    omega
  · intro h;rw [h]

structure RowCell (p : Profile) (b : Buffers) (v : Address) (i : Nat) : Prop where
  scratch : inside (b.scratch p) v 2
  stack : inside (b.stack p) v 2
  aligned : v.toNat % 2 = 0
  offset : v.toNat = i

theorem cells (g : Geometry p b) (h : j < 292) :
    RowCell p b (rowAt p b j) ((b.stage p).toNat+96+4*j) ∧
    RowCell p b (rowAt p b j + 2) ((b.stage p).toNat+96+4*j+2) := by
  have shift : rowAt p b j + 2 = b.slot p (96+4*j+2) := by
    unfold rowAt Buffers.slot
    rw [BitVec.ofNat_add (96+4*j) 2,BitVec.add_assoc];rfl
  rw [shift]
  have align := g.facts.alignment
  have a := g.slotInside (off := 96+4*j) (n := 2) (by omega) (by decide)
  have c := g.slotInside (off := 96+4*j+2) (n := 2) (by omega) (by decide)
  have one := g.stageOffset (off := 96+4*j) (by omega)
  have two := g.stageOffset (off := 96+4*j+2) (by omega)
  unfold rowAt
  refine ⟨⟨a.1,a.2,?_,?_⟩,⟨c.1,c.2,?_,?_⟩⟩ <;> omega

end Quic.CertExts.Registered
