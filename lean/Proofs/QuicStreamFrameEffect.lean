import Expected.QuicStreamFrameEffect
import Proofs.QuicStreamFrameReport

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (submem)

variable {p : Profile} {b : Buffers} {m t u : Bytes}
    {slots : List (Nat × Address)} {r : Result}

theorem Geometry.recordHit (g : Geometry p b) {i : Nat} (hi : i < 160) :
    b.record.Contains (StreamRead.address b.packet i) :=
  offset_in g.record (a := b.packet) (includes (Nat.le_refl 160)) hi

theorem Geometry.wireHit (g : Geometry p b) {i : Nat} (hi : i < b.wire.size) :
    b.wire.Contains (StreamRead.address b.output i) :=
  offset_in g.wire (a := b.output) (includes (Nat.le_refl b.wire.size)) hi

theorem Installed.wire (bank : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : b.wire.Contains v) : t v.toNat = m v.toNat :=
  bank.outside v (fun w => g.wireStack v hit (submem (Geometry.scratchStack p b) w))

theorem Installed.deferred (bank : Installed p b m t slots) (g : Geometry p b)
    (publish : u = reported b t 0 0) : Effect p b m u .deferred := by
  subst u
  refine ⟨⟨rfl,?_,fun _ => g.countWords t 0 0,(by intro _ _ bad; cases bad),?_⟩,?_,?_⟩
  · intro i hi
    have hit := g.recordHit hi
    exact congrArg UInt8.toBitVec ((g.outsideReport (g.countRecord _ hit)).trans (bank.record g hit))
  · intro i hi _
    have hit := g.wireHit hi
    exact congrArg UInt8.toBitVec ((g.outsideReport (g.countWire _ hit)).trans (bank.wire g hit))
  · intro v away
    exact (g.outsideReport away.2.2.1).trans (bank.outside v away.2.2.2)
  · intro bad
    exact (bad rfl).elim

theorem Installed.rejected (bank : Installed p b m t slots) (g : Geometry p b)
    (failure : r = .invalid ∨ r = .tooSmall) : Effect p b m t r := by
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,fun v hit => bank.outside v hit.2.2.2,
    fun _ v away _ => bank.outside v away⟩
  · intro i hi
    rcases failure with rfl|rfl <;> exact congrArg UInt8.toBitVec (bank.record g (g.recordHit hi))
  · rcases failure with rfl|rfl <;> simp [Result.status]
  · rcases failure with rfl|rfl <;> simp
  · intro i hi _
    exact congrArg UInt8.toBitVec (bank.wire g (g.wireHit hi))

theorem blockedAnswer (m : Bytes) (blocked : admitted b.q = false) :
    answer b m = .deferred := by simp [answer,outcome,reference,blocked]

end Quic.StreamFrame.Registered
