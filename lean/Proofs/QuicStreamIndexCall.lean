import Expected.QuicStreamIndexCall
import Proofs.QuicStreamIndexArithmetic
import Proofs.QuicPut24Contract

namespace Quic.StreamIndex.Registered
open Quic.Baseline Quic.Put24.Contract

private def validSite (p : Profile) (site : Site) : Bool :=
  directDisplacement p site.call == some (-(Int.ofNat site.offset)) &&
    decide (decodeResume p site.continuation = some ⟨site.stackOutput, destination p site.caller⟩) &&
    decide (decodePrepare p site.setup = some ⟨streamRegister p site.caller, Quic.StreamAt.metadataOffset,
      site.stackInput, site.stackOutput⟩)

theorem roster : RosterExpected := by
  intro p site h
  have all : (incoming p).all (validSite p) = true := by
    cases p <;> decide +kernel
  simpa only [validSite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using
    List.all_eq_true.mp all site h

theorem prepare_equal : PrepareExpected := by
  intro p load byte executable slotPtr output stack base slot register linked source
  obtain ⟨_, site, member, call, inputAt, outAt, _, _, _, _⟩ := linked
  refine ⟨site, member, _, call, (roster p site member).2.2, ?_⟩
  have delta : base + slot - base = slot := by bv_omega
  rw [inputAt, outAt]
  simp only [Prepare.execute, source site member call, delta]

theorem continue_equal : ContinueExpected := by
  intro p load byte executable slotPtr output stack table slot layout readWord linked value
  obtain ⟨entry, site, membership, call, _, out, _, _, _, _⟩ := linked
  refine ⟨site, membership, call, ?_, (roster p site membership).2.1, ?_⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, call, entry, BitVec.ofInt_neg, positive]
    bv_omega
  · rw [← out, value, inverse layout]

end Quic.StreamIndex.Registered
