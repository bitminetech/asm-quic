import Proofs.QuicFramesOutReadWord
import Proofs.QuicFramesOutCells
import Proofs.QuicFramesOutLimits
import Proofs.QuicFramesOutScope

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (wordAt subvalid subinside)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}

def Buffers.atByte (b : Buffers) (n : Nat) := b.cursor + BitVec.ofNat 64 n
def Buffers.limit (b : Buffers) := b.output + 1184

theorem spaceAddress (b : Buffers) :
    b.arena + BitVec.ofNat 64 b.spaceOffset = b.sprec := by
  simp only [Buffers.spaceOffset,Buffers.sprec,Buffers.connection,
    BitVec.ofNat_add,BitVec.add_assoc]

theorem Geometry.spaceRange (g : Geometry p b) : inside b.state b.sprec 496 := by
  apply subinside (g.connRange)
  exact inside_offset (subvalid g.state g.connRange)
    (d := 344 + 496*b.space) (by have := g.space; change _ ≤ 2520; omega) (by decide)

theorem Geometry.spaceRead (g : Geometry p b) {i : Nat} (fit : i + 8 ≤ 496) :
    inside b.state (b.sprec + BitVec.ofNat 64 i) 8 :=
  subinside g.spaceRange (inside_offset (subvalid g.state g.spaceRange) fit (by decide))

theorem Geometry.packetID (g : Geometry p b) : inside b.record (b.packet + 32) 8 :=
  inside_offset g.record (d := 32) (by simp [Buffers.record,Buffers.args]) (by decide)

theorem Geometry.packetAligned (g : Geometry p b) : (b.packet + 32).toNat % 8 = 0 := by
  have addr : (b.packet + 32).toNat = b.packet.toNat+32 :=
    offset_nat g.record (d := 32) (w := 8) (by simp [Buffers.record,Buffers.args]) (by decide)
  rw [addr,Nat.add_mod,g.aligned _ (by simp)]

theorem Installed.packetID (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.packet+32) = wordAt m (b.packet+32)) :
    wordAt t (b.packet+32) = BitVec.ofNat 64 b.space := by
  have eq := sameWord g.record g.packetID (fun _ => bank.record g)
  rw [eq,← initial,← fields.space,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Geometry.twoArgs (g : Geometry p b) : inside b.args b.request 16 := by
  simpa using inside_offset g.args (d := 0) (w := 16) (by simp [Buffers.record,Buffers.args]) (by decide)

end Quic.FramesOut.Registered
