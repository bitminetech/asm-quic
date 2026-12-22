import Expected.QuicFrameAckPairData

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.TPRead.Registered (readsImage)
open Quic.Vget (relativeAddress)
structure Block (p : Profile) (b : Buffers) (exec : Address → Prop) (rd : Address → BitVec 8)
    (atPC : Address) (code : List UInt8) : Prop where
  valid : (Region.mk atPC code.length).Valid
  fixed : ∀ v, (Region.mk atPC code.length).Contains v → untouched p b v
  image : readsImage rd atPC code
  fetch : ∀ i < code.length, exec (relativeAddress atPC i)

structure Images {p : Profile} (l : Load p) (b : Buffers) (exec : Address → Prop)
    (rd : Address → BitVec 8) (body decoder : List UInt8) : Prop where
  slide : NoWrap l
  pair : Block p b exec rd (b.child .pair) body
  single : Block p b exec rd (b.child .single) decoder
  edges : ∀ e ∈ (V2.Linked.sites p).incoming ++ (V2.Linked.sites p).nested,
    Block p b exec rd (e.site + l.slide - BitVec.ofNat 64 e.setup.length)
      (e.setup ++ e.bytes ++ e.resumeBytes)

variable {p : Profile} {l : Load p} {b : Buffers} {exec : Address → Prop} {rd read : Address → BitVec 8} {body decoder code : List UInt8}

end Quic.FrameAck.Registered.PairCall
