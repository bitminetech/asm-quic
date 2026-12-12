import Proofs.QuicAssignIDsScan
import Proofs.QuicAssignIDsGeometry

namespace Quic.AssignIDs

open Baseline

theorem readFixed (k : Public) {a : Address}
    (h : a ∈ [k.layout.offset, address k.layout.state streamTableOffset, k.layout.openedWord,
      address k.layout.conn roleOffset, address k.layout.conn peerLimitOffset,
      address k.layout.conn headOffset]) : a ∈ readAddresses k := List.mem_append_left _ h

theorem readRow (k : Public) {row : Flag} (h : row ∈ k.links) {a : Address}
    (ha : a ∈ [k.layout.idWord row.1, address (k.layout.stream row.1) nextOffset]) :
    a ∈ readAddresses k := List.mem_append_right _ (List.mem_flatMap.mpr ⟨row, h, ha⟩)

theorem writePending (k : Public) {slot : Nat} (h : (slot,true) ∈ k.links) :
    k.layout.idWord slot ∈ writeAddresses k :=
  List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(slot,true), h, rfl⟩)

structure Domains (k : Public) (links : List Flag) : Prop where
  id : ∀ row ∈ links, k.layout.idWord row.1 ∈ readAddresses k
  next : ∀ row ∈ links, address (k.layout.stream row.1) nextOffset ∈ readAddresses k
  pending : ∀ slot, (slot,true) ∈ links → k.layout.idWord slot ∈ writeAddresses k

theorem Domains.clear {k : Public} {links : List Flag} (h : Domains k links) (slot : Nat) :
    Domains k (AssignIDs.clear slot links) := by
  constructor
  · intro row belongs
    obtain ⟨orig, mem, eq, _⟩ := clearMem belongs
    exact eq ▸ h.id orig mem
  · intro row belongs
    obtain ⟨orig, mem, eq, _⟩ := clearMem belongs
    exact eq ▸ h.next orig mem
  · intro row belongs
    obtain ⟨⟨v, flag⟩, mem, eq, available⟩ := clearMem belongs
    change v = row at eq
    have bit : flag = true := available rfl
    subst v
    subst flag
    exact h.pending row mem

theorem oldestLength (links : List Flag) : (oldestFirst links).length ≤ links.length := by
  have := (pendingSublist links.reverse).length_le
  simpa [oldestFirst] using this

end Quic.AssignIDs
