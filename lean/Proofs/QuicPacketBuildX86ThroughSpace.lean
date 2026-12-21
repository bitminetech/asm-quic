import Proofs.QuicPacketBuildX86SpaceBack
import Proofs.QuicPacketBuildX86Prepare

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
def spaceRoute (α : Type) (p : Profile) (b : Buffers) (k : SpaceID) :
    List (Observation (Sum SpaceLog α)) :=
  (((.step (firstEvent b) :: (initLog p b).map Observation.step) ++
    (prepareLog p b).map Observation.step) ++
    [Observation.step (callEvent p b k.call)]) ++
    [.nested .space (.inl (pnTrace p b k))]

theorem throughSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children Cpu)
    (k : SpaceID) (key : k.value = BitVec.ofNat 64 a.b.space) :
    ∃ t, Route engine os.profile a.b (spaceChildren a rest)
        (spaceRoute rest.Log os.profile a.b k) a.initial t ∧
      Active a t 57 (BitVec.ofNat 64 a.b.start) ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        ((88,k.offset) :: dataSlots a) := by
  obtain ⟨s,u,beg,prep,act,before,arg,out⟩ := prepare e (spaceChildren a rest) k key
  obtain ⟨edge,child⟩ := enterSpace (k := k) e z act before arg out
  obtain ⟨t,call,ev⟩ := child.run e z rest
  exact ⟨t,.append (.append (.append beg (.block prep (prepareScope e)))
    (.block edge (callScope e k.call))) call,spaceBack act e child ev⟩

end Quic.PacketBuild.X86_64
