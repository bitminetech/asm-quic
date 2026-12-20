import Proofs.QuicFramesOutWire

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

open Quic.StreamFrame.Registered (ByteWrite Placed)

def fallback : List UInt8 := [28,12,0,0]

theorem placedFallback {m₁ m₂ m₃ : Bytes} (g : Geometry p b) (fit : b.start+n+4 ≤ 1184)
    (b0 : ByteWrite m m₁ (b.atByte n) 28)
    (b1 : ByteWrite m₁ m₂ (b.atByte (n+1)) 12)
    (b2 : ByteWrite m₂ m₃ (b.atByte (n+2)) 0)
    (b3 : ByteWrite m₃ t (b.atByte (n+3)) 0) :
    Placed m t (b.atByte n) fallback := by
  have part : Placed m m₂ (b.atByte n) [28,12] :=
    placedAppend g b0.single b1.single (by simp;omega)
  have more : Placed m m₃ (b.atByte n) [28,12,0] :=
    placedAppend g part b2.single (by simp;omega)
  exact placedAppend g more b3.single fit

theorem Geometry.wireFour (g : Geometry p b) (fit : b.start+n+4 ≤ 1184) :
    writes p b (b.atByte n) 4 := by
  refine .inr (.inr (.inl ?_))
  rw [byteAddr]
  exact inside_offset g.wire fit (by decide)

theorem fallbackBytes (q : Request) (flags : UInt64) (app : flags &&& 1024 ≠ 0)
    (early : q.space ≠ 2) : closeBytes q flags = fallback := by
  rw [closeBytes,if_neg app,if_neg early];rfl

end Quic.FramesOut.Registered
