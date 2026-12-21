import Proofs.QuicPacketBuildSpaceLink
import Proofs.QuicPacketBuildCells

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subinside)

variable {p : Profile} {b : Buffers}

def Buffers.selection (b : Buffers) : SpaceID :=
  if b.space = 0 then .initial else if b.space = 1 then .handshake else .application

theorem Geometry.selection (g : Geometry p b) :
    b.selection.value = BitVec.ofNat 64 b.space ∧ b.connection + b.selection.offset = b.sprec := by
  have := g.space
  unfold Buffers.selection Buffers.sprec
  rcases (show b.space = 0 ∨ b.space = 1 ∨ b.space = 2 by omega) with h|h|h <;>
    rw [h] <;> exact ⟨rfl,rfl⟩

theorem Geometry.slotRead (g : Geometry p b) {i : Nat} (fit : i+8 ≤ frame p) :
    reads p b (cell p b i) 8 :=
  .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord fit (by decide)))))

end Quic.PacketBuild.Registered
