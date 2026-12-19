import Proofs.QuicTPReadFraming

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint)

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur first last : Address}
  {wire tail body v rest : Wire} {q : Pending} {slots : List (Nat × Address)} {id n : Varint}

theorem LoopMemory.move (h : LoopMemory p b m t cur wire q slots)
    (remaining : Remaining b m first body) : LoopMemory p b m t first body q slots :=
  ⟨h.tracked,h.words,h.token,remaining⟩

theorem LoopMemory.advance (h : LoopMemory p b m t first body q slots)
    (fit : n.val ≤ body.length) :
    LoopMemory p b m t (first + BitVec.ofNat 64 n.val) (body.drop n.val) q slots :=
  h.move (h.unread.drop n.val fit)

/-- The value and the unread suffix share a boundary. The value itself
    may be empty, but this boundary is strictly beyond the header start. -/
structure Span (b : Buffers) (m : Bytes) (cur first last : Address)
    (wire v rest : Wire) (id : Nat) : Prop where
  decoded : field wire = some (id,v,rest)
  payload : Segment b m first last v
  remaining : Remaining b m last rest
  firstBound : cur.toNat + 2 ≤ first.toNat
  shrink : rest.length + v.length + 2 ≤ wire.length
  lastNonzero : last ≠ 0

theorem Header.span (h : Header b m cur wire id n first body) (fit : n.val ≤ body.length) :
    Span b m cur first (first + BitVec.ofNat 64 n.val) wire (body.take n.val) (body.drop n.val) id.val := by
  obtain ⟨eq,payload,remaining,_,nz,_⟩ := h.value fit
  exact ⟨eq,payload,remaining,h.progress,field_bound eq,nz⟩

theorem Span.positive {key : Nat} (h : Span b m cur first last wire v rest key) :
    cur.toNat < last.toNat ∧ rest.length < wire.length := by
  have := h.firstBound
  have := h.payload.size
  have := h.shrink
  omega

theorem Span.unknown {key : Nat} (h : Span b m cur first last wire v rest key)
    (unknown : 16 < key) (c : Context) (q : Pending) (fuel : Nat) :
    parse c (fuel+1) q wire = parse c fuel q rest := by
  have := h.shrink
  cases wire with
  | nil => simp at this
  | cons x xs =>
    rw [parse,h.decoded]
    simp [accept,unknown]

end Quic.TPRead.Registered
