import Expected.QuicSlotCall

namespace Quic.Slot.Registered

open Quic.Put24.Contract

theorem roster : RosterExpected := by
  intro p site present
  cases p <;> simp [incoming] at present <;> rcases present with rfl | rfl <;> decide +kernel

theorem continued : ContinueExpected := by
  intro p load byte executable kind state stack table count stride handle output linked
  obtain ⟨entry, _, _, _, _, _, site, member, edgeKind, callSite, _⟩ := linked
  refine ⟨site, member, edgeKind, ?_, (roster p site member).2.2⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, callSite, entry, BitVec.ofInt_neg, positive]
    bv_omega

end Quic.Slot.Registered
