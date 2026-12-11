import Expected.QuicConnIndexCall
import Proofs.QuicConnIndexArithmetic
import Proofs.QuicPut24Contract

namespace Quic.ConnIndex.Registered
open Quic.Baseline Quic.Put24.Contract

private def validSite (p : Profile) (site : Site) : Bool :=
  directDisplacement p site.call == some (-(Int.ofNat site.offset)) &&
    match decodeResume p site.continuation with
    | none => false
    | some resume =>
      resume.stackOffset == (stackInputs p).2 &&
      resume.loadLength + resume.storeLength == site.continuation.length &&
      decide ((resume.storeWidth, resume.fieldOffset) = callerField site.caller)

theorem roster : RosterExpected := by
  intro p site h
  have all : (incoming p).all (validSite p) = true := by
    cases p <;> decide +kernel
  have checked := List.all_eq_true.mp all site h
  simp only [validSite, Bool.and_eq_true, beq_iff_eq] at checked
  refine ⟨checked.1, ?_⟩
  generalize hd : decodeResume p site.continuation = r at checked
  cases r with
  | none => simp at checked
  | some resume => exact ⟨resume, rfl, by simpa [and_assoc] using checked.2⟩

theorem continue_equal : ContinueExpected := by
  intro p load byte executable slotPtr output stack table slot layout object readWord linked value
  obtain ⟨entry, site, membership, call, _, out, _, _, _, _⟩ := linked
  obtain ⟨_, resume, decode, displacement, length, fields⟩ := roster p site membership
  refine ⟨site, membership, resume, call, ?_, decode, ?_⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, call, entry, BitVec.ofInt_neg, positive]
    bv_omega
  · have width : resume.storeWidth = (callerField site.caller).1 := congrArg Prod.fst fields
    have field : resume.fieldOffset = (callerField site.caller).2 := congrArg Prod.snd fields
    have supported : (callerField site.caller).1 = 2 ∨ (callerField site.caller).1 = 8 := by
      cases site.caller <;> decide
    simp only [continueAt, displacement, length, ← out, value, inverse layout,
      BitVec.add_assoc, BitVec.ofNat_add, width, field, fits_destination layout _ supported]

end Quic.ConnIndex.Registered
