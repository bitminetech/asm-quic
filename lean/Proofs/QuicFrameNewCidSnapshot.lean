import Proofs.QuicFrameNewCidFrame
import Proofs.QuicStreamDropRxWords
import Proofs.QuicFrameStreamFields

namespace Quic.FrameNewCid.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {m : Bytes} {p : Profile}

theorem Geometry.packetCap (g : Geometry p b) : 48 + b.capacity < 2^64 := by
  have a := g.source
  have t := g.stack
  have apart := g.stackSep b.source (by simp)
  have size : 48 < (b.stack p).size := by change 48 < writable p + p.stack; cases p <;> decide
  change 48 + b.source.size < 2^64
  unfold Region.Valid at a t
  by_cases empty : b.source.size = 0
  · omega
  by_cases le : b.source.base.toNat ≤ (b.stack p).base.toNat
  · have before := apart (b.stack p).base
    unfold Region.Contains at before
    omega
  have after := apart b.source.base
  unfold Region.Contains at after
  omega

def cpuRead (m : Bytes) (v : Address) := (m v.toNat).toBitVec

theorem packetSlice (g : Geometry p b) (r : Resources b m) :
    wire r.q (view m b.packet) = V3.slice (cpuRead m) b.packet b.first b.stop := by
  have size : 48 + b.stop < 2^64 := g.packetCap
  have valid : b.packet.toNat + b.capacity ≤ 2^64 := g.source
  have ordered := g.order
  simp only [Resources.q,Buffers.args,Buffers.capacity] at *
  unfold wire V3.slice Vget.wireBytes
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b.stop-b.first < 2^64 by omega)]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  change i < b.stop - b.first at hi
  change view m b.packet (b.first + i) = _
  simp only [cpuRead,Vget.relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b.first < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.packet.toNat+b.first < 2^64 by omega),
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show b.packet.toNat+(b.first+i) < 2^64 by omega),
    UInt8.ofBitVec_toBitVec,view,Nat.add_assoc]

end Quic.FrameNewCid.Registered
