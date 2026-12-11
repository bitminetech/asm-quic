import Expected.QuicStreamAtCall
import Proofs.QuicStreamAtArithmetic
import Proofs.QuicPut24Contract

namespace Quic.StreamAt.Registered
open Quic.Baseline Quic.Put24.Contract

private def validSite (p : Profile) (site : Site) : Bool :=
  directDisplacement p site.call == some (-(Int.ofNat site.offset)) &&
    match decodeResume p site.continuation with
    | none => false
    | some resume =>
      resume.stackOffset == site.stackOffset &&
      resume.loadLength + resume.addLength == site.continuation.length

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
  | some resume => exact ⟨resume, rfl, by simpa using checked.2⟩

theorem continue_equal : ContinueExpected := by
  intro p load byte executable output stack table index layout readWord linked value
  obtain ⟨entry, site, membership, call, out, _, _, _, _⟩ := linked
  obtain ⟨_, resume, decode, displacement, length⟩ := roster p site membership
  refine ⟨site, membership, resume, call, ?_, decode, ?_, slot_fits layout⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, call, entry, BitVec.ofInt_neg, positive]
    bv_omega
  · simp only [continueAt, displacement, length, ← out, value, BitVec.add_assoc, BitVec.ofNat_add]

end Quic.StreamAt.Registered
