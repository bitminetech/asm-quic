import Proofs.QuicPacketBuildPN
import Proofs.QuicPacketBuildFrameGeometry

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def frameStart (b : Buffers) (xs : List UInt8) (gap : Nat) := b.start+sizeWithPN xs gap

def frameSlots (p : Profile) (b : Buffers) (n : Nat) (slots : List (Nat × Address)) :=
  (sharedOffset p+16, BitVec.ofNat 64 n)::
  (sharedOffset p+8, BitVec.ofNat 64 b.spaceOffset)::
  (sharedOffset p, BitVec.ofNat 64 b.connOffset)::slots

theorem connDelta (b : Buffers) : b.connection - b.arena = BitVec.ofNat 64 b.connOffset := by
  rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]

theorem spaceDelta (b : Buffers) : b.sprec - b.arena = BitVec.ofNat 64 b.spaceOffset := by
  rw [← spaceAddress,BitVec.add_comm,BitVec.add_sub_cancel]

theorem frameCell (p : Profile) (b : Buffers) (i : Nat) :
    scratchAt p b 0 + BitVec.ofNat 64 i = scratchAt p b i := by
  simp only [scratchAt,cell,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]

theorem Installed.rotate {p : Profile} {b : Buffers} {m t : Quic.HeapAlloc.Bytes} {x y z slots}
    (h : Installed p b m t (x::y::z::slots)) : Installed p b m t (z::x::y::slots) := by
  have incl : ∀ c ∈ z::x::y::slots, c ∈ x::y::z::slots := by
    simp only [List.mem_cons]
    grind
  exact ⟨h.outside,fun _ _ hit => h.value _ _ (incl _ hit),fun _ _ hit => h.aligned _ _ (incl _ hit)⟩

end Quic.PacketBuild.Registered
