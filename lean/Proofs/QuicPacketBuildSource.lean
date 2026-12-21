import Proofs.QuicPacketBuildFour

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}

theorem longDestSize (b : Buffers) (m : Bytes) : (longDest b m).length = 6+b.destinationSize := by
  rw [longDest,List.length_append,Transfer.length];rfl

theorem sourceStart (b : Buffers) :
    b.atByte (6+b.destinationSize)+1 = b.atByte (7+b.destinationSize) := by
  rw [atByte_next,show 6+b.destinationSize+1 = 7+b.destinationSize by omega]

theorem sourceEnd (b : Buffers) (n i : Nat) (eq : n+i = 15) :
    b.atByte (n+b.destinationSize)+BitVec.ofNat 64 i = b.atByte (15+b.destinationSize) := by
  change address (b.atByte _) i = _
  rw [atByte_add,show n+b.destinationSize+i = 15+b.destinationSize by omega]

theorem Prefix.source (h : Prefix p b m t slots (longDest b m ++ [8])) (g : Geometry p b)
    (store : u = Quic.StreamFree.Registered.written t (b.atByte (7+b.destinationSize))
      (wordAt m (b.connection+96))) : Prefix p b m u slots (longBytes b m) := by
  have := g.start
  have := g.cid
  rw [longBytes,g.sourceBytes]
  subst u
  exact h.add g (wordPlaced _ _ _ (g.atByteBound (by omega)))
    (by rw [List.length_append,longDestSize,List.length_singleton];omega)
    (by simp [wordBytes];omega)

end Quic.PacketBuild.Registered
