import Proofs.QuicTPReadCopyArea
import Proofs.QuicTPReadRebind

namespace Quic.TPRead.Registered
open Quic.Put24.Contract (Profile)

abbrev Trace := Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace CopyTrace)

def charge : Trace → Nat := decoderCharge (cidCharge List.length)

variable {S : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
    {s t : S} {n : Nat}
    {run : S → S → Prop} {witness : S → S → List Quic.Vget.TraceEvent → Prop}
    {cid : S → S → Prop} {cert : S → S → CIDTrace → Prop}
    {old : S → S → Prop} {check : S → S → CopyTrace → Prop}
    {log : List (Observation (withDecoder (withCID (copies old check) cid cert) run witness).Log)}

/-- A route with a uniform bound for arbitrary copy costs never enters
    the copy child. Its decoder and comparison calls remain unchanged. -/
theorem Route.rebindCopy (next : S → S → Prop) (grant : S → S → CopyTrace → Prop)
    (path : Route cpu p b (withDecoder (withCID (copies old check) cid cert) run witness) log s t)
    (bound : cost (decoderCharge (cidCharge (fun _ => n+1))) log ≤ n) :
    Route cpu p b (withDecoder (withCID (copies next grant) cid cert) run witness) log s t := by
  induction path with
  | block steps scope => exact .block steps scope
  | append _ _ left right =>
    erw [costAppend] at bound
    exact .append (left (Nat.le_trans (Nat.le_add_right _ _) bound))
      (right (Nat.le_trans (Nat.le_add_left _ _) bound))
  | @call s t event k present atEntry execution proof unique =>
    cases k with
    | varint => cases event <;> exact .call .varint present atEntry execution proof unique
    | cid =>
      cases event with
      | inl => exact False.elim proof
      | inr ev => cases ev <;> exact .call .cid present atEntry execution proof unique
    | copy =>
      cases event with
      | inl => exact False.elim proof
      | inr ev =>
        cases ev with
        | inl => exact False.elim proof
        | inr =>
          change n+1 ≤ n at bound
          omega

end Quic.TPRead.Registered
