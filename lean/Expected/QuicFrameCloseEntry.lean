import Expected.QuicFrameCloseLayout

namespace Quic.FrameClose.Registered
open Quic.Baseline Quic.HeapAlloc

def word (mem : Bytes) (v : Address) := BitVec.ofNat 64 (readLE mem v.toNat 8)

def packetBytes (b : Buffers) (mem : Bytes) :=
  Vget.wireBytes (BitVec.ofNat 64 (b.stop-b.first)) (fun v => (mem v.toNat).toBitVec)
    (Lookup.atByte b.packet b.first)

/-- Project just the connection and clock words that affect draining. -/
def snapshot (b : Buffers) (mem : Bytes) : Snapshot :=
  ⟨word mem (b.state + 8), word mem (b.state + 72), word mem b.now,
   word mem (b.state + 0x8e0), word mem (b.state + 0x8e8), word mem (b.state + 0x830)⟩

def outcome (b : Buffers) (mem : Bytes) :=
  reference (snapshot b mem) b.app (packetBytes b mem)

structure Agrees (b : Buffers) (mem : Bytes) : Prop where
  first : word mem b.request = BitVec.ofNat 64 b.first
  stop : word mem (b.request+8) = BitVec.ofNat 64 b.stop
  kind : word mem (b.request+16) = if b.app then 29 else 28
  tag : b.app = true → ∃ rest, packetBytes b mem = 29 :: rest

end Quic.FrameClose.Registered
