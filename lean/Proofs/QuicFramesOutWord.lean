import Proofs.QuicFramesOutInitial

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

theorem Geometry.connAligned (g : Geometry p b) {i : Nat} (fit : i + 8 ≤ 2520)
    (al : i % 8 = 0) : (b.connection + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have h := offset_nat (subvalid g.state g.connRange) fit (by decide)
  have align := g.aligned b.arena (by simp)
  rw [h,g.connection_nat]
  have := g.connAlign
  omega

theorem Geometry.spaceAligned (g : Geometry p b) {i : Nat} (fit : i + 8 ≤ 496)
    (al : i % 8 = 0) : (b.sprec + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have off : 344 + 496*b.space + i + 8 ≤ 2520 := by have := g.space;omega
  rw [Buffers.sprec,BitVec.add_assoc,← BitVec.ofNat_add]
  exact g.connAligned off (by omega)

theorem Installed.phase (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word) (old : Views word m) :
    wordAt t (b.connection+8) = b.phase.toBitVec := by
  have hit := g.connectionRead (i := 8) (by decide)
  exact (bank.arenaWord g hit).trans ((old _ (subvalid g.state hit)).symm.trans fields.phase)

theorem Installed.ranges (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word) (old : Views word m) :
    (wordAt t (b.sprec+72)).toNat = b.ranges.length := by
  have hit := g.spaceRead (i := 72) (by decide)
  exact (congrArg BitVec.toNat ((bank.arenaWord g hit).trans
    (old _ (subvalid g.state hit)).symm)).trans fields.nranges

theorem phase_eq (b : Buffers) : b.phase.toBitVec = 3 ↔ b.phase = 3 := by
  change b.phase.toBitVec = (3 : UInt64).toBitVec ↔ _
  exact ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩

theorem ranges_eq {x : Address} (h : x.toNat = b.ranges.length) :
    x = 0 ↔ b.ranges = [] := by
  rw [← BitVec.toNat_inj,h]
  simp

end Quic.FramesOut.Registered
