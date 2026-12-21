import Proofs.QuicStreamTellReadWord

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid subinside wordAt submem)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {d n : Nat} {queue : List Segment}

theorem Geometry.streamInside (g : Geometry p b) :
    inside b.state b.stream 352 := inside_offset g.state g.slot.2 (by decide)

theorem Geometry.streamRead (g : Geometry p b) (fit : d+n ≤ 352) (pos : 0 < n) :
    inside b.state (b.stream + BitVec.ofNat 64 d) n :=
  subinside g.streamInside (inside_offset (subvalid g.state g.streamInside) fit pos)

theorem Geometry.streamAligned (g : Geometry p b) (fit : d+8 ≤ 352) (aligned : d%8 = 0) :
    (b.stream + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have ad : (b.stream + BitVec.ofNat 64 d).toNat = b.stream.toNat+d :=
    offset_nat (subvalid g.state g.streamInside) fit (by decide)
  rw [ad,g.stream_nat]
  have := g.aligned b.arena (by simp)
  have := g.streamAlign
  omega

theorem Installed.state (h : Installed p b m t slots) (g : Geometry p b)
    (x : Address) (hit : b.state.Contains x) : t x.toNat = m x.toNat :=
  h.outside x (fun other => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp)
    x hit (submem (Geometry.scratchStack p b) other))

theorem Installed.streamField (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d+8 ≤ 352) :
    wordAt t (b.stream + BitVec.ofNat 64 d) = read64At (localBytes b m) (b.layout.stream+d) := by
  rw [sameWord g.state (g.streamRead fit (by decide)) (bank.state g)]
  have ad : (b.stream + BitVec.ofNat 64 d).toNat = b.stream.toNat+d :=
    offset_nat (subvalid g.state g.streamInside) fit (by decide)
  simp only [wordAt,ad,g.stream_nat,read64At,HeapAlloc.readLE,localBytes,Nat.add_assoc]

theorem Installed.flagsWord (bank : Installed p b m t slots) (g : Geometry p b) (xs : List Segment) :
    wordAt t (b.stream + 48) = flags (readState b m xs) :=
  bank.streamField g (d := 48) (by decide)

theorem Installed.idWord (bank : Installed p b m t slots) (g : Geometry p b) :
    wordAt t (b.stream + 32) = (readRequest b m).id :=
  bank.streamField g (d := 32) (by decide)

structure Deferred (b : Buffers) (m : Bytes) (xs : List Segment) : Prop where
  pending : flags (readState b m xs) &&& 2 ≠ 0
  unassigned : (readRequest b m).id = -1
  localStream : flags (readState b m xs) &&& 1 = 0

theorem Deferred.unchanged (h : Deferred b m queue) :
    reference (readRequest b m) (readState b m queue) = readState b m queue := by
  rw [reference,if_neg h.pending,if_pos ⟨h.unassigned,h.localStream⟩]

end Quic.StreamTell.Registered
