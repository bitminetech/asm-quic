import Proofs.QuicFrameNewCidSpace

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

abbrev frame := writable

abbrev Buffers.fp (b : Buffers) (p : Profile) := b.stackBase p

def Buffers.staged (b : Buffers) (p : Profile) :=
  b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 64
  | .linuxRV => 80
  | _ => 32)

abbrev Buffers.capacity (b : Buffers) := b.stop

def Resources.q {m : HeapAlloc.Bytes} (_ : Resources b m) := b.args

namespace Geometry

theorem event (g : Geometry p b) : b.input.Valid := g.input

theorem state (g : Geometry p b) : b.arena.Valid := g.arena

theorem fp_nat (g : Geometry p b) : (b.fp p).toNat = b.sp.toNat - frame p := g.stack_nat

theorem fp_aligned (g : Geometry p b) : (b.fp p).toNat % 16 = 0 := by
  have := g.below
  have := g.stackAlign
  rw [g.fp_nat]
  cases p <;> simp only [frame,writable,Profile.stack] at * <;> omega

theorem frameValid (g : Geometry p b) : (Region.mk (b.fp p) (frame p)).Valid := g.scratch

theorem frameWord (g : Geometry p b) {off w : Nat} (fit : off + w ≤ frame p) (pos : 0 < w) :
    inside (b.scratch p) (b.fp p + BitVec.ofNat 64 off) w :=
  HeapAlloc.Registered.inside_offset g.frameValid fit pos


theorem inStack (h : inside (b.scratch p) v n) : inside (b.stack p) v n :=
  subinside (scratchStack p b) h

variable (g : Geometry p b)
include g

theorem frame_slot {d : Nat} (eq : v = b.fp p + BitVec.ofNat 64 d) (fit : d + n ≤ frame p)
    (pos : 0 < n) (align : d % 8 = 0) : inside (b.scratch p) v n ∧
    v.toNat = (b.fp p).toNat + d ∧ v.toNat % 8 = 0 := by
  subst v
  refine ⟨g.frameWord fit pos, offset_nat g.frameValid fit pos, ?_⟩
  have := g.fp_aligned
  have eq : (b.fp p + BitVec.ofNat 64 d).toNat = (b.fp p).toNat + d :=
    offset_nat g.frameValid fit pos
  omega

end Geometry

end Quic.FrameNewCid.Registered
