import Proofs.QuicPeerStreamSpace

namespace Quic.PeerStream.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def localAt : Profile → Nat
  | .linuxRV => 112
  | .linuxX86 | .macosX86 | .windowsX86 => 0
  | _ => 96

namespace Geometry

theorem inStack (h : inside (b.scratch p) v n) : inside (b.stack p) v n :=
  subinside (scratchStack p b) h

variable (g : Geometry p b)
include g

theorem slot {d : Nat} (eq : v = b.fp p + BitVec.ofNat 64 d) (fit : d + n ≤ frame p)
    (pos : 0 < n) (align : d % 8 = 0) : inside (b.scratch p) v n ∧
    v.toNat = (b.fp p).toNat + d ∧ v.toNat % 8 = 0 := by
  subst v
  refine ⟨g.frameWord fit pos, offset_nat g.frameValid fit pos, ?_⟩
  have := g.fp_aligned
  have eq : (b.fp p + BitVec.ofNat 64 d).toNat = (b.fp p).toNat + d :=
    offset_nat g.frameValid fit pos
  omega

omit g in
theorem local_eq (b : Buffers) (p : Profile) :
    b.localBase p = b.fp p + BitVec.ofNat 64 (localAt p) := by
  cases p <;> simp [Buffers.localBase, frame,
    Profile.stack, localAt, BitVec.add_assoc]

theorem locals : inside (b.scratch p) (b.localBase p) 8 ∧
    (b.localBase p).toNat = (b.fp p).toNat + (localAt p) ∧ (b.localBase p).toNat % 8 = 0 :=
  g.slot (local_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem nested : inside (b.scratch p) (b.childSP p) p.stack := by
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

end Geometry

end Quic.PeerStream.Registered
