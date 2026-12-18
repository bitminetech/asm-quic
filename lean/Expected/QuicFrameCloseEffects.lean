import Expected.QuicFrameCloseEntry

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc

abbrev Stores := List (Address × Address)

def applyWords (m : Bytes) (xs : Stores) : Bytes :=
  xs.foldl (fun mem x => (Write.mk x.1.toNat 8 x.2.toNat).apply mem) m

def writes (b : Buffers) : Option Update → Stores
  | none => []
  | some u => (b.state + 88,u.reason) :: ConnDrain.connectionWrites b.state u.drain

def after (b : Buffers) (orig : Bytes) : Bytes :=
  applyWords orig (writes b (outcome b orig).2)

end Quic.FrameClose.Registered
