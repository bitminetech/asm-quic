import Proofs.QuicOnClientHelloRemember
import Proofs.QuicOnClientHelloFrontPublic

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.TPRead (Wire)
open Quic.HeapAlloc (Bytes)

inductive OfferList where
  | versions
  | groups
  deriving DecidableEq

namespace OfferList

def tag : OfferList → Nat
  | .versions => 43
  | .groups => 10

def sizeField (kind : OfferList) : Wire → Option (Nat × Wire) :=
  match kind with
  | .versions => byte
  | .groups => OnEE.word

def record (q : Offers) (vs : List Nat) : OfferList → Offers
  | .versions => {q with tls13 := q.tls13 || vs.contains 772}
  | .groups => {q with x25519 := q.x25519 || vs.contains 29, p256 := q.p256 || vs.contains 23}

def add (k : OfferList) (q : Offers) (v : Nat) := record q [v] k

theorem record_nil (q : Offers) (k : OfferList) : record q [] k = q := by
  cases k <;> simp [record]

theorem record_cons (q : Offers) (k : OfferList) (v : Nat) (vs : List Nat) :
    record q (v::vs) k = record (k.add q v) vs k := by
  cases k <;> simp [record,add,Bool.or_assoc]

theorem versionHit (q : Offers) :
    add .versions q 772 = {q with tls13 := true} := by simp [add,record]

theorem versionMiss (q : Offers) {v : Nat} (miss : v ≠ 772) :
    add .versions q v = q := by simp [add,record,Ne.symm miss]

theorem firstGroup (q : Offers) :
    add .groups q 29 = {q with x25519 := true} := by simp [add,record]

theorem secondGroup (q : Offers) :
    add .groups q 23 = {q with p256 := true} := by simp [add,record]

theorem groupMiss (q : Offers) {v : Nat} (first : v ≠ 29) (second : v ≠ 23) :
    add .groups q v = q := by simp [add,record,Ne.symm first,Ne.symm second]

private theorem rotate (x y z : Address) : x ||| (y ||| z) = y ||| (x ||| z) := by
  rw [← BitVec.or_assoc,BitVec.or_comm x y,BitVec.or_assoc]

private theorem forceBit (c : Bool) (mask tail : Address) :
    mask ||| ((if c then mask else 0) ||| tail) = mask ||| tail := by
  cases c <;> simp [← BitVec.or_assoc]

theorem versionFlag (q : Offers) :
    indicators {q with tls13 := true} = indicators q ||| 1 := by
  rw [BitVec.or_comm (indicators q)]
  simp only [indicators,if_true,BitVec.or_assoc,forceBit]

private theorem repeated (x y : Address) : x ||| (x ||| y) = x ||| y := by
  rw [← BitVec.or_assoc,BitVec.or_self]

theorem groupFlag (q : Offers) :
    indicators {q with x25519 := true} = indicators q ||| 32 := by
  cases h : q.x25519 <;>
    simp [indicators,h,BitVec.or_assoc,BitVec.or_comm,rotate,repeated]

theorem p256Flag (q : Offers) :
    indicators {q with p256 := true} = indicators q ||| 64 := by
  cases h : q.p256 <;>
    simp [indicators,h,BitVec.or_assoc,BitVec.or_comm,rotate,repeated]

theorem reference (q : Offers) (k : OfferList) (off : Nat) (value : Wire) :
    offer q k.tag off value =
      ((exactList k.sizeField value).bind pairs).map (fun vs => record q vs k) := by
  cases k with
  | versions =>
    cases h : exactList byte value with
    | none => simp [offer,tag,sizeField,h]
    | some xs => cases r : pairs xs <;> simp [offer,tag,sizeField,h,r,record]
  | groups =>
    cases h : exactList OnEE.word value with
    | none => simp [offer,tag,sizeField,h]
    | some xs => cases r : pairs xs <;> simp [offer,tag,sizeField,h,r,record]

end OfferList

variable {b : Buffers} {m : Bytes} {cur last : Address} {xs ys : Wire} {n : Nat}

theorem Window.matches (h : Window b m cur last xs ys) (room : b.lengthRoom) (size : n < 65536) :
    cur + BitVec.ofNat 64 n = last ↔ n = xs.length := by
  rw [← BitVec.toNat_inj,h.span.candidate room size,← h.extent]
  omega

theorem Window.moveByte {hi : UInt8} {p} {t : Bytes}
    (w : Window b m cur last (hi::xs) ys) (g : Geometry p b)
    (change : DecoderChange p b m t) : Window b t (cur+1) last xs ys := by
  have := w.extent
  simp only [List.length_cons] at this
  refine ⟨(Span.advance (xs := [hi]) (ys := xs ++ ys) w.span).preserved g change.kept,?_⟩
  rw [BitVec.toNat_add,show (1 : Address).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  omega

end Quic.OnClientHello.Registered
