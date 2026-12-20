import Proofs.QuicAppFramesPairedVisit

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {q : State} {orig m t : Bytes} {xs : List Slot}
    {slots : List (Nat × Address)}

theorem Geometry.spaceValue (g : Geometry p b) {prior current : Word}
    (old : Views prior orig) (now : Views current t) (fields : Inputs b prior)
    (data : DataView p b orig m q xs) (bank : Installed p b m t slots) :
    current (b.request+8) = b.gate.spaceFlags.toBitVec := by
  have hit := g.requestRead (d := 8) (by decide)
  have fit : (b.request+8).toNat+8 ≤ 2^64 := subvalid g.args hit
  rw [now _ fit,← fields.space,old _ fit]
  exact (bank.argument g (d := 8) (by decide)).trans
    (sameWord g.args hit (fun v live => data.keep v
      (g.protectedRead (r := b.args) (by simp [Buffers.inputs]) live)))

theorem connDelta (b : Buffers) :
    b.connection - b.arena = BitVec.ofNat 64 b.connOffset := by
  rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]

theorem streamDelta (b : Buffers) (i : UInt32) :
    b.stream i - b.arena = BitVec.ofNat 64 (b.streamOffset i) := by
  rw [Buffers.stream,BitVec.add_comm,BitVec.add_sub_cancel]

end Quic.AppFrames.Registered
