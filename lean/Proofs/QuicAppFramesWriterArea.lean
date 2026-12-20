import Expected.QuicAppFramesWriter
import Proofs.QuicAppFramesControlView
import Proofs.QuicAppFramesIndexLink

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {calls : Calls p} {layout : WriterMap p}
    {l : Load p} {s : State} {job : Stream} {n : Nat}

theorem lowMask (v : Address) :
    v &&& 7 = BitVec.ofNat 64 (v.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat]
  change v.toNat &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change v.toNat % 8 = _
  omega

theorem splitMask (v : Address) : (v &&& (-8)) + (v &&& 7) = v := by
  rw [BitVec.add_eq_or_of_and_eq_zero,← BitVec.and_or_distrib_left]
  · exact BitVec.and_allOnes
  · rw [BitVec.and_assoc,BitVec.and_comm _ (v &&& 7),BitVec.and_assoc]
    simp

theorem Geometry.cursorLow (g : Geometry p b) (n : Nat) :
    b.atByte n &&& 7 = BitVec.ofNat 64 ((b.q.skip+n)%8) := by
  rw [lowMask]
  have al := g.aligned b.output (by simp)
  simp only [Buffers.atByte,Buffers.cursor,BitVec.toNat_add,BitVec.toNat_ofNat]
  congr 1
  omega

theorem alignedCursor (b : Buffers) (n : Nat) :
    alignedOutput b n + BitVec.ofNat 64 ((b.q.skip+n)%8) = b.atByte n := by
  rw [alignedOutput,BitVec.add_assoc,← BitVec.ofNat_add,
    Nat.sub_add_cancel (Nat.mod_le _ _),BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem Geometry.cursorHigh (g : Geometry p b) (n : Nat) :
    b.atByte n &&& (-8) = alignedOutput b n := by
  have split := splitMask (b.atByte n)
  rw [g.cursorLow] at split
  have eq := congrArg (fun x : Address => x - BitVec.ofNat 64 ((b.q.skip+n)%8))
    (split.trans (alignedCursor b n).symm)
  simpa only [BitVec.add_sub_cancel] using eq

theorem Geometry.alignedOutput (g : Geometry p b) (n : Nat) :
    (Registered.alignedOutput b n).toNat % 8 = 0 := by
  have := g.aligned b.output (by simp)
  simp only [Registered.alignedOutput,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem writerCursor (b : Buffers) (calls : Calls p) (layout : WriterMap p) (s : State) (job : Stream) :
    (writer b calls layout s job).cursor = b.atByte s.wire.length := alignedCursor _ _

theorem Geometry.writerWire (g : Geometry p b) (room : s.wire.length ≤ b.q.room) :
    let w := (writer b calls layout s job).wire
    w.Valid ∧ ∀ v, w.Contains v → b.wire.Contains v := by
  let n := s.wire.length
  let d := b.q.skip+n - (b.q.skip+n)%8
  let len := (b.q.skip+n)%8 + (b.q.room - n)
  have span : d + len = b.q.skip+b.q.room := by unfold d len n;omega
  change (Region.mk (Registered.alignedOutput b n) len).Valid ∧ _
  by_cases pos : 0 < len
  · have hit : inside b.wire (Registered.alignedOutput b n) len :=
      inside_offset g.wire (d := d) (Nat.le_of_eq span) pos
    exact ⟨subvalid g.wire hit,fun _ hv => submem hit hv⟩
  · have empty : len = 0 := by omega
    change _ ∧ ∀ v, (Region.mk (Registered.alignedOutput b n) len).Contains v → _
    rw [empty]
    exact ⟨by simp [Region.Valid];have := BitVec.isLt (Registered.alignedOutput b n);omega,
      by intro v hit;simp [Region.Contains] at hit;omega⟩

theorem writerStackBase (b : Buffers) (calls : Calls p) (layout : WriterMap p) (s : State) (job : Stream) :
    (writer b calls layout s job).stackBase p = b.stackBase p := by
  change childSP p b - BitVec.ofNat 64 (StreamOut.Registered.writable p) = _
  rw [childSP,Buffers.fp,Buffers.stackBase,writable,depth,BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega

theorem Geometry.writerStack (g : Geometry p b) :
    let w := (writer b calls layout s job).stack p
    inside (b.scratch p) w.base w.size ∧ w.base.toNat + w.size = (b.fp p).toNat := by
  have := g.below
  simp only [StreamOut.Registered.Buffers.stack,writerStackBase,inside,Buffers.scratch,
    g.stack_nat,g.fp_nat,writable,depth] at *
  omega

end Quic.AppFrames.Registered
