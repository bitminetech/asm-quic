import Expected.QuicStreamTellActionCall

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def actionCode (b : Buffers) (image : List UInt8) : Region := ⟨b.child .action,image.length⟩

structure ActionSpan (p : Profile) (b : Buffers) (image : List UInt8) : Prop where
  valid : (actionCode b image).Valid
  protectedData : ∀ v, (actionCode b image).Contains v → untouched p b v
  apart : (b.code p).Disjoint (actionCode b image)

end Quic.StreamTell.Registered
