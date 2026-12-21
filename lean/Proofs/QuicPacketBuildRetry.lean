import Proofs.QuicPacketBuildSource

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

def retryCount (b : Buffers) := if b.client then b.tokenSize else 0
def retryBudget (b : Buffers) := 1161 - b.start - b.destinationSize

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {xs : List UInt8} {w : Word}

theorem Prefix.role (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fields : Inputs b w) (init : w (b.connection+16) = wordAt m (b.connection+16)) :
    wordAt t (b.connection+16) = if b.client then 0 else 1 := by
  rw [h.read g (x := b.connection+16) (g.connectionRead (i := 16) (by decide)),← init,fields.role]

theorem Prefix.tokenSize (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fields : Inputs b w) (init : w (b.connection+336) = wordAt m (b.connection+336)) :
    wordAt t (b.connection+336) = BitVec.ofNat 64 b.tokenSize := by
  rw [h.read g (x := b.connection+336) (g.connectionRead (i := 336) (by decide)),← init,← fields.tokenSize,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Prefix.tokenOffset (h : Prefix p b m t slots xs) (g : Geometry p b)
    (fields : Inputs b w) (init : w (b.connection+328) = wordAt m (b.connection+328)) :
    wordAt t (b.connection+328) = BitVec.ofNat 64 b.tokenOffset := by
  rw [h.read g (x := b.connection+328) (g.connectionRead (i := 328) (by decide)),← init,← fields.token,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Inputs.retryBound (h : Inputs b w) : retryCount b < 2^64 := by
  unfold retryCount
  split
  · rw [← h.tokenSize];exact BitVec.isLt _
  · decide

theorem Geometry.spaceZero (g : Geometry p b) :
    BitVec.ofNat 64 b.space = 0 ↔ b.space = 0 := by
  have := g.space
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl

theorem Geometry.remaining (g : Geometry p b) :
    b.output+1176-b.atByte (15+b.destinationSize) = BitVec.ofNat 64 (retryBudget b) := by
  have lim := g.start
  have cid := g.cid
  have eq : 1176 = b.start + (15+b.destinationSize) + retryBudget b := by
    unfold retryBudget;omega
  have sum : b.output+1176 = b.atByte (15+b.destinationSize) + BitVec.ofNat 64 (retryBudget b) := by
    change b.output+BitVec.ofNat 64 1176 = _
    rw [eq]
    simp only [Buffers.atByte,Buffers.cursor,BitVec.ofNat_add,BitVec.add_assoc]
  rw [sum,BitVec.add_comm,BitVec.add_sub_cancel]

theorem Inputs.tooLarge (h : Inputs b w) :
    (BitVec.ofNat 64 (retryBudget b)).toNat < (BitVec.ofNat 64 (retryCount b)).toNat ↔
      retryBudget b < retryCount b := by
  have small : retryBudget b < 2^64 := by unfold retryBudget;omega
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt h.retryBound]

end Quic.PacketBuild.Registered
