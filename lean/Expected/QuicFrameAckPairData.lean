import Expected.QuicFrameAckPairRegions

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.V2.Registered (Public)
variable {p : Profile} {b : Buffers} {wire : Wire}

def widthAt (bs : Wire) (i : Nat) : Nat :=
  if hi : i < bs.length then 2 ^ (bs[i].toBitVec.toNat / 64) else 0

def key (p : Profile) (b : Buffers) (wire : Wire) : Public :=
  let bs := window .extra wire
  let a := widthAt bs 0
  ⟨b.child .pair,b.child .single,b.entry + BitVec.ofNat 64 (Call.extra.next p),
    childSP p b,b.slot p,arg p b 16,arg p b 24,clipped .extra wire,a,widthAt bs a⟩

end Quic.FrameAck.Registered.PairCall
