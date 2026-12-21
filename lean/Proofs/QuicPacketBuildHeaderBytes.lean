import Proofs.QuicPacketBuildPrefix

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

def shortTag (b : Buffers) : UInt8 := (0x43 : UInt8) ||| (b.keyPhase.toUInt8 <<< 2)
def shortBytes (b : Buffers) (m : Bytes) := [shortTag b] ++ (destMove b 1).data m

def longTag (b : Buffers) : UInt8 := if b.space = 0 then 0xc3 else 0xe3
def longFixed (b : Buffers) : List UInt8 :=
  [longTag b,0,0,0,1,UInt8.ofNat b.destinationSize]
def longDest (b : Buffers) (m : Bytes) := longFixed b ++ (destMove b 6).data m
def longBytes (b : Buffers) (m : Bytes) := longDest b m ++ [8] ++ (sourceMove b).data m

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {xs : List UInt8} {w : Word} {d : Byte}

theorem Geometry.cursorByte (g : Geometry p b) : Quic.HeapFree.Registered.inside b.wire b.cursor 1 := by
  simpa [Buffers.atByte] using g.wireByte (n := 0) (by have := g.start;omega)

theorem Geometry.phaseBit (g : Geometry p b) : b.keyPhase = 0 ∨ b.keyPhase = 1 := by
  have := g.keyPhase
  have cases : b.keyPhase.toNat = 0 ∨ b.keyPhase.toNat = 1 := by omega
  exact cases.imp (fun eq => UInt64.toNat_inj.mp eq) (fun eq => UInt64.toNat_inj.mp eq)

theorem Prefix.destSize (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fields : Inputs b w)
    (init : w (b.connection+104) = wordAt m (b.connection+104)) :
    wordAt t (b.connection+104) = BitVec.ofNat 64 b.destinationSize := by
  rw [h.read g (x := b.connection+104) (g.connectionRead (i := 104) (by decide)),← init,← fields.destination,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Prefix.phase (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fields : Inputs b w)
    (init : w (b.connection+1992) = wordAt m (b.connection+1992)) :
    wordAt t (b.connection+1992) = b.keyPhase.toBitVec := by
  rw [h.read g (x := b.connection+1992) (g.connectionRead (i := 1992) (by decide)),← init,fields.keyPhase]

theorem shortBytes_size (b : Buffers) (m : Bytes) :
    (shortBytes b m).length = 1+b.destinationSize := by
  rw [shortBytes,List.length_append,Transfer.length];rfl

theorem longBytes_size (b : Buffers) (m : Bytes) :
    (longBytes b m).length = 15+b.destinationSize := by
  simp only [longBytes,longDest,List.length_append,Transfer.length]
  change 6+b.destinationSize+1+8 = _
  omega

theorem shortBytes_eq (b : Buffers) (m : Bytes) (w : Word)
    (view : ∀ x : Address, m x.toNat = UInt8.ofBitVec (d x)) :
    shortBytes b m = shortHeader (request b w d) := by
  simp only [shortBytes,destMove,Transfer.data,view,shortHeader,shortTag,request,StreamRead.snapshot]
  rfl

theorem longBytes_eq (g : Geometry p b)
    (view : ∀ x : Address, m x.toNat = UInt8.ofBitVec (d x))
    (init : w (b.connection+96) = wordAt m (b.connection+96)) :
    longBytes b m = longHeader (request b w d) := by
  rw [longBytes,g.sourceBytes,← init]
  simp only [longDest,longFixed,longTag,destMove,Transfer.data,view,longHeader,request,frames,
    StreamRead.snapshot,List.length_map,List.length_range]
  rfl

end Quic.PacketBuild.Registered
