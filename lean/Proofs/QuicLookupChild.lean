import Proofs.QuicLookupBounds

namespace Quic.Lookup
open Quic.Baseline (Region)
open Quic.Put24.Contract (Profile)
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Inputs Pointers Machine Entered Agrees Loans)

variable {p : Profile} {k : TableKind}

theorem enter {d : Data p k} (m : Machine p) {s : m.Input}
    (a : m.ready d.ch k s) (ptr : m.ptr s = d.b.ptrs p k)
    (v : Agrees d.v (m.values s)) : Entered m d.ch k d.b.size s := by
  refine ⟨a,?_⟩
  rw [ptr]
  have h := d.slotLoans
  exact ⟨by rw [← v.table,← v.count,← v.stride];exact h.state,
    h.code,h.stack,h.aligned,h.callerFrame,h.returnSlot,h.words,h.separate,h.outputState,h.outputCode⟩

theorem candidateWithin (d : Data p k) (yes : d.v.valid) :
    Within ⟨d.b.state + d.v.offset,8⟩ d.b.ram ∧ (d.b.state + d.v.offset).toNat % 8 = 0 := by
  obtain ⟨_,_,addr,aligned,finish,width⟩ :=
    Slot.candidate_address _ _ _ _ _ _ _ d.layout yes
  have ext := d.layout.stateExtent
  refine ⟨?_,aligned⟩
  simp only [Within,Region.Valid,Buffers.ram,Inputs.offset]
  omega

theorem innerBound (d : Data p k) {v : Inputs} (agree : Agrees d.v v) (yes : v.valid) :
    Within ⟨d.b.state + v.offset,8⟩ d.b.ram ∧ (d.b.state + v.offset).toNat % 8 = 0 := by
  rw [← agree.offset]
  exact candidateWithin d (agree.valid.mpr yes)

end Quic.Lookup
