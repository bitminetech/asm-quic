import Expected.QuicStreamFrameRegions

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)

def byteView (m : Bytes) : Byte := fun a => (m a.toNat).toBitVec
def wordView (m : Bytes) : Word := fun a => BitVec.ofNat 64 (readLE m a.toNat 8)

def answer (b : Buffers) (m : Bytes) := outcome b (wordView m) (byteView m)

structure Effect (p : Profile) (b : Buffers) (m t : Bytes) (r : Result) : Prop where
  delivered : Delivery b (byteView m) r (BitVec.ofNat 64 r.status) (wordView t) (byteView t)
  outside : ∀ v, untouched p b v → t v.toNat = m v.toNat
  rollback : r.status ≠ 0 → ∀ v : Address, ¬ (b.scratch p).Contains v →
    ¬ b.wire.Contains v → t v.toNat = m v.toNat

end Quic.StreamFrame.Registered
