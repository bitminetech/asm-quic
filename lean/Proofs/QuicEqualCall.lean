import Expected.QuicEqualCall
import Std.Tactic.BVDecide

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

private def validSite (p : Profile) (site : Site) : Bool :=
  site.call.length == p.callLength &&
  directDisplacement p site.call == some (-(Int.ofNat site.offset)) &&
  match decodeResume p site.first site.second with
  | none => false
  | some offset => decide (8 ≤ offset)

theorem tailRoster : TailRosterExpected := by
  intro p
  constructor
  · cases p <;> rfl
  intro site member
  constructor
  · have checked : (tailIncoming p).all (fun s =>
        tailDisplacement p s.jump == some (-(Int.ofNat s.offset))) = true := by
      cases p <;> decide +kernel
    exact eq_of_beq (List.all_eq_true.mp checked site member)
  · intro slide
    have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [BitVec.ofInt_neg, positive]
    bv_omega

theorem roster : RosterExpected := by
  intro p site h
  have all : (incoming p).all (validSite p) = true := by
    cases p <;> decide +kernel
  have checked := List.all_eq_true.mp all site h
  simp only [validSite, Bool.and_eq_true, beq_iff_eq] at checked
  refine ⟨checked.1.1, checked.1.2, ?_⟩
  generalize hd : decodeResume p site.first site.second = r at checked
  cases r with
  | none => simp at checked
  | some offset => exact ⟨offset, rfl, by simpa using checked.2⟩

theorem continueEqual : ContinueExpected := by
  intro p load byte executable countPointer output stack readWord linked
  obtain ⟨entry, site, membership, offset, decode, call, _, out, _⟩ := linked
  obtain ⟨width, _, observed, tested, lower⟩ := roster p site membership
  rw [decode] at tested
  have same := Option.some.inj tested
  subst observed
  refine ⟨site, membership, offset, lower, ?_, ?_, decode, by rw [← out]⟩
  · have positive : BitVec.ofInt 64 (Int.ofNat site.offset) = BitVec.ofNat 64 site.offset :=
      BitVec.ofInt_natCast 64 site.offset
    rw [load.callIdentity, load.entryIdentity, call, entry, BitVec.ofInt_neg, positive]
    bv_omega
  · simp [continuation, width]

end Quic.Equal.Registered
