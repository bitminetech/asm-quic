import Proofs.QuicPacketBuildRISCV64SpaceBack
import Proofs.QuicPacketBuildRISCV64Prepare

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
def spaceRoute (α : Type) (b : Buffers) (k : SpaceID) (initial : RAMMachine) :
    List (Observation (Sum SpaceLog α)) :=
  (((.step (observe b.entry 0 initial) :: (initLog b).map Observation.step) ++
    (prepareLog b).map Observation.step) ++
    [Observation.step (callEvent b k.call)]) ++
    [.nested .space (.inl (pnTrace b k))]

theorem throughSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (k : SpaceID) (key : k.value = BitVec.ofNat 64 a.b.space) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest)
        (spaceRoute rest.Log a.b k a.initial) a.initial t ∧
      Active l a t 56 (BitVec.ofNat 64 a.b.start) ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
        ((168,k.offset) :: dataSlots a) := by
  obtain ⟨s,u,beg,prep,act,before,arg,out⟩ := prepare e (spaceChildren a rest) k key
  obtain ⟨edge,child⟩ := enterSpace (k := k) e z act before arg out
  obtain ⟨t,call,ev⟩ := child.run e z rest
  exact ⟨t,.append (.append (.append beg (.block prep (prepareScope e)))
    (.block edge (callScope e k.call))) call,spaceBack act e child ev⟩

end Quic.PacketBuild.RISCV64
