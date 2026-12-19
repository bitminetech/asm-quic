import Expected.QuicFrameNewCidPublic
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameStreamSelectors

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.FrameStream (sliceLength)
open EthLib.Networking.Quic (Varint)

variable {p : Profile} {b : Buffers} {m : Bytes}

theorem selectors_eq (g : Geometry p b) (r : Resources b m) :
    selectors b m = FrameStream.Registered.tags (cpuRead m) b.packet b.stop b.first 2 := by
  unfold selectors FrameStream.Registered.tags
  exact congrArg (FrameStream.Registered.widths 2) (packetSlice g r)

def info (f : V3.Bytes) (base : Address) (stop i : Nat) (seq prior : Varint) : Prefix :=
  ⟨seq.val,prior.val,i,if i < stop then lengthAt f base i else 0⟩

theorem metadata_eq {seq prior : Varint} {j i : Nat} (g : Geometry p b) (r : Resources b m)
    (endAt : i ≤ b.stop)
    (one : Varint.decodeList (V3.slice (cpuRead m) b.packet b.first b.stop) =
      .ok (seq,V3.slice (cpuRead m) b.packet j b.stop))
    (two : Varint.decodeList (V3.slice (cpuRead m) b.packet j b.stop) =
      .ok (prior,V3.slice (cpuRead m) b.packet i b.stop)) :
    metadata b m = some (info (cpuRead m) b.packet b.stop i seq prior) := by
  have bound : 48 + b.stop < 2^64 := g.packetCap
  have cap : b.stop < 2^64 := by omega
  have body : wire b.args (view m b.packet) = V3.slice (cpuRead m) b.packet b.first b.stop :=
    packetSlice g r
  have L := sliceLength (cpuRead m) b.packet i b.stop cap
  unfold metadata
  rw [body]
  simp only [prefixData,one,two,info,L,show b.stop - (b.stop - i) = i by omega]
  by_cases h : i < b.stop
  · rw [firstByte cap h,if_pos h]
    rfl
  · have empty : V3.slice (cpuRead m) b.packet i b.stop = [] :=
      List.eq_nil_of_length_eq_zero (L.trans (by omega))
    rw [empty,if_neg h]; rfl

end Quic.FrameNewCid.Registered
