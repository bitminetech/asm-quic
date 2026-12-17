import Expected.QuicStreamFreeLinked

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def localInput : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxX86 | .windowsX86 | .macosX86 => 32
  | .linuxRV => 112

def localOutput (p : Profile) := localInput p + 8

def localRelease (p : Profile) := localInput p + 16

/-- In addition to matching the linked site, each callee must decode the
    same call and observe exactly the continuation at the caller's PC. -/
theorem conn_edge (p : Profile) :
    let edge := (linkMap p).conn
    ∃ site ∈ ConnAt.Registered.incoming p,
    edge.site = ConnAt.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
    site.call = edge.call ∧ site.continuation = edge.resume ∧
    site.stackOffset = localOutput p := by
  cases p <;> refine ⟨_, List.mem_cons_self, ?_⟩ <;> decide +kernel

theorem slot_edge (p : Profile) :
    let edge := (linkMap p).slot
    ∃ site ∈ StreamAt.Registered.incoming p,
    edge.site = StreamAt.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
    site.call = edge.call ∧ site.continuation = edge.resume ∧
    site.stackOffset = localOutput p := by
  cases p <;> refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩ <;> decide +kernel

theorem index_edge (p : Profile) :
    let edge := (linkMap p).index
    ∃ site ∈ StreamIndex.Registered.incoming p,
    edge.site = StreamIndex.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
    site.setup = edge.setup ∧ site.stackInput = localInput p ∧
    site.call = edge.call ∧ site.continuation = edge.resume ∧
    site.stackOutput = localOutput p := by
  cases p <;> refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩ <;> decide +kernel

theorem send_edge (p : Profile) :
    let edge := (linkMap p).send
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 9) rfl, ?_⟩ <;> decide +kernel

theorem receive_edge (p : Profile) :
    let edge := (linkMap p).receive
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 10) rfl, ?_⟩ <;> decide +kernel

end Quic.StreamFree.Registered
