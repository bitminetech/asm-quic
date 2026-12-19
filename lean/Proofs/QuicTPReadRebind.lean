import Proofs.QuicTPReadCharge
import Proofs.QuicTPReadNumeric
import Proofs.QuicTPReadIdentity
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.Registered
open Quic.Put24.Contract (Profile)

variable {S : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
    {s t : S} {rest : Children S} {n : Nat}
    {run : S → S → Prop} {witness : S → S → List Quic.Vget.TraceEvent → Prop}
    {old : S → S → Prop} {cert : S → S → CIDTrace → Prop}
    {log : List (Observation (withDecoder (withCID rest old cert) run witness).Log)}

/-- A route whose cost stays bounded even when every non-decoder call
    costs more than the budget cannot use another child. -/
theorem Route.rebindCID (next : S → S → Prop) (grant : S → S → CIDTrace → Prop)
    (path : Route cpu p b (withDecoder (withCID rest old cert) run witness) log s t)
    (bound : cost (decoderCharge (fun _ => n+1)) log ≤ n) :
    Route cpu p b (withDecoder (withCID rest next grant) run witness) log s t := by
  induction path with
  | block steps scope => exact .block steps scope
  | append _ _ left right =>
    erw [costAppend] at bound
    exact .append (left (Nat.le_trans (Nat.le_add_right _ _) bound))
      (right (Nat.le_trans (Nat.le_add_left _ _) bound))
  | @call s t event k present atEntry execution proof unique =>
    cases k with
    | varint => cases event <;> exact .call .varint present atEntry execution proof unique
    | copy =>
      cases event with
      | inl => exact False.elim proof
      | inr ev => cases ev <;> exact .call .copy present atEntry execution proof unique
    | cid =>
      cases event with
      | inl => exact False.elim proof
      | inr =>
        change n+1 ≤ n at bound
        omega

def withoutToken (q : Pending) (key : Nat) : Prop := key ≠ 2 ∨ key ∈ q.seen

theorem handled {q : Pending} {key : Nat} (h : withoutToken q key) :
    numeric q key ∨ ∃ k : Identity, key = k.key ∧ key ∉ q.seen := by
  rw [numeric_iff]
  by_cases seen : key ∈ q.seen
  · exact .inl (.inl seen)
  by_cases other : key ∉ [0,2,15,16]
  · exact .inl (.inr other)
  have ne := h.resolve_right seen
  have other' := Classical.byContradiction other
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other'
  rcases other' with rfl|rfl|rfl|rfl
  · exact .inr ⟨.original,rfl,seen⟩
  · contradiction
  · exact .inr ⟨.initial,rfl,seen⟩
  · exact .inr ⟨.retry,rfl,seen⟩

end Quic.TPRead.Registered
