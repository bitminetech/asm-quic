import Proofs.QuicPacketBuildLeading

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFrame.Registered (ByteWrite Placed)

variable {p : Profile} {b : Buffers} {m t : Bytes} {n : Nat}

theorem placedFour {m₁ m₂ m₃ : Bytes} {x y z w : UInt8} (g : Geometry p b) (fit : b.start+n+4 ≤ 1184)
    (b0 : ByteWrite m m₁ (b.atByte n) x)
    (b1 : ByteWrite m₁ m₂ (b.atByte (n+1)) y)
    (b2 : ByteWrite m₂ m₃ (b.atByte (n+2)) z)
    (b3 : ByteWrite m₃ t (b.atByte (n+3)) w) :
    Placed m t (b.atByte n) [x,y,z,w] := by
  have part : Placed m m₂ (b.atByte n) [x,y] :=
    placedAppend g b0.single b1.single (by simp;omega)
  have more : Placed m m₃ (b.atByte n) [x,y,z] :=
    placedAppend g part b2.single (by simp;omega)
  exact placedAppend g more b3.single fit

theorem Geometry.wireFour (g : Geometry p b) (fit : b.start+n+4 ≤ 1184) :
    writes p b (b.atByte n) 4 := by
  refine .inr (.inr (.inl ?_))
  rw [byteAddr]
  exact inside_offset g.wire fit (by decide)

theorem Geometry.wireEight (g : Geometry p b) (fit : b.start+n+8 ≤ 1184) :
    writes p b (b.atByte n) 8 := by
  refine .inr (.inr (.inl ?_))
  rw [byteAddr]
  exact inside_offset g.wire fit (by decide)

theorem Geometry.longSpace (g : Geometry p b) (ok : b.space ≠ 2) :
    b.space = 0 ∨ b.space = 1 := by
  have := g.space
  omega

theorem Geometry.sizeByte (g : Geometry p b) :
    (BitVec.ofNat 64 b.destinationSize).setWidth 8 = (UInt8.ofNat b.destinationSize).toBitVec := by
  simp
  rfl

end Quic.PacketBuild.Registered
