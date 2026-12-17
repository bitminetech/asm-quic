import Expected.QuicConnFreeLinked

namespace Quic.ConnFree.Registered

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
theorem slot_edge (p : Profile) :
    let edge := (linkMap p).slot
    ∃ site ∈ StreamAt.Registered.incoming p,
    edge.site = StreamAt.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
    site.call = edge.call ∧ site.continuation = edge.resume ∧
    site.stackOffset = localOutput p := by
  cases p <;> refine ⟨_, List.mem_cons_self, ?_⟩ <;> decide +kernel

theorem tls_edge (p : Profile) :
    let edge := (linkMap p).tls
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 0) rfl, ?_⟩ <;> decide +kernel

theorem history_edge (p : Profile) :
    let edge := (linkMap p).history
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 1) rfl, ?_⟩ <;> decide +kernel

theorem ring_edge (p : Profile) :
    let edge := (linkMap p).ring
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 2) rfl, ?_⟩ <;> decide +kernel

theorem token_edge (p : Profile) :
    let edge := (linkMap p).token
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 3) rfl, ?_⟩ <;> decide +kernel

theorem tx_edge (p : Profile) :
    let edge := (linkMap p).tx
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 4) rfl, ?_⟩ <;> decide +kernel

theorem rx_edge (p : Profile) :
    let edge := (linkMap p).rx
    ∃ site ∈ HeapFree.Registered.edges p,
      site.linkedEntry = (linkMap p).heapEntry ∧ site.linkedCall = edge.site ∧
      site.bytes = edge.call ∧ site.continuation = edge.resume := by
  cases p <;> refine ⟨_, List.mem_of_getElem? (i := 5) rfl, ?_⟩ <;> decide +kernel

end Quic.ConnFree.Registered
