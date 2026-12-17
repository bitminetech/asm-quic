import Expected.QuicStreamNewContract
import Expected.QuicAllocSlotLinked

namespace Quic.StreamNew.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def localInput : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxX86 | .windowsX86 | .macosX86 => 32
  | .linuxRV => 112

def localOutput (p : Profile) := localInput p + 8

theorem alloc_edge (p : Profile) :
    let edge := (linkMap p).alloc
    ∃ site ∈ AllocSlot.Registered.edges p, site.linkedEntry = (linkMap p).allocEntry ∧
      site.linkedCall = edge.site ∧ site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩ <;> decide +kernel

theorem conn_edge (p : Profile) :
    let edge := (linkMap p).conn
    ∃ site ∈ ConnIndex.Registered.incoming p,
      (linkMap p).connEntry = ConnIndex.Registered.linkedEntry p ∧
      edge.site = ConnIndex.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
      ConnIndex.Registered.setup p = edge.setup ∧ site.call = edge.call ∧ site.continuation = edge.resume ∧
      ConnIndex.Registered.stackInputs p = (localInput p, localOutput p) := by
  cases p <;> refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩ <;> decide +kernel

theorem index_edge (p : Profile) :
    let edge := (linkMap p).index
    ∃ site ∈ StreamIndex.Registered.incoming p,
      (linkMap p).indexEntry = StreamIndex.Registered.linkedEntry p ∧
      edge.site = StreamIndex.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
      site.setup = edge.setup ∧ site.stackInput = localInput p ∧
      site.call = edge.call ∧ site.continuation = edge.resume ∧
      site.stackOutput = localOutput p := by
  cases p <;> refine ⟨_, List.mem_cons_self, ?_⟩ <;> decide +kernel

end Quic.StreamNew.Registered
