import Expected.QuicSlotCall

namespace Quic.Slot.Registered

open Quic.Put24.Contract

theorem roster : RosterExpected := by
  intro p site present
  cases p <;> simp [incoming] at present <;> rcases present with rfl | rfl <;> decide +kernel

theorem continued : ContinueExpected := by
  intro p load byte executable kind state stack table count stride handle output readWord offset linked word
  obtain ⟨entry, _, _, _, _, out, site, member, edgeKind, callSite, _⟩ := linked
  refine ⟨site, member, edgeKind, ?_, (roster p site member).2.2, ?_⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, callSite, entry, BitVec.ofInt_neg, positive]
    bv_omega
  · simp [continueAt, ← out, word, pointer]

end Quic.Slot.Registered
