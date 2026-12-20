import Proofs.QuicOnClientHelloRemaining

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.TPRead (Wire)

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur : Address} {xs : Wire}
  {hi lo : UInt8} {n : Nat}

theorem Span.dropRandom (h : Span b m cur xs) (size : 32 ≤ xs.length) :
    Span b m (cur+32) (xs.drop 32) := by
  have split : Span b m cur (xs.take 32 ++ xs.drop 32) := by simpa
  have step := Span.advance split
  rw [List.length_take,Nat.min_eq_left size] at step
  exact step

theorem Span.atEnd (h : Span b m cur xs) : b.stop.toNat ≤ cur.toNat ↔ xs = [] := by
  have last := h.last
  rw [← List.length_eq_zero_iff]
  omega

theorem randomTruncated {wire : Wire} (h : OnEE.word wire = some (771,xs))
    (bad : xs.length ≤ 32) (ctx : TPRead.Context) (retry : Bool) (prior : OnClientHello.State) :
    reference ctx retry prior wire = (306,prior) := by
  have short : xs.drop 32 = [] := List.drop_eq_nil_of_le bad
  simp [reference,prepare,parse,decode,h,short,byte,Bind.bind,Except.bind,OnEE.malformed]
  rfl

end Quic.OnClientHello.Registered
