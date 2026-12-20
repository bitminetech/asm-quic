import Proofs.QuicOnClientHelloInnerField

namespace Quic.OnClientHello.Registered

open Quic.TPRead (Wire)
open Quic.Baseline

inductive ListHeader where
  | versions
  | groups
  | shares
  deriving DecidableEq

namespace ListHeader

def tag : ListHeader → Nat
  | .versions => 43
  | .groups => 10
  | .shares => 51

def width : ListHeader → Address
  | .versions => 1
  | _ => 2

def sizeField : ListHeader → Wire → Option (Nat × Wire)
  | .versions => byte
  | _ => OnEE.word

theorem exactNone {k : ListHeader} {xs : Wire} (bad : k.sizeField xs = none) :
    exactList k.sizeField xs = none := by simp [exactList,bad]

theorem exactSize {k : ListHeader} {xs tail : Wire} {n : Nat}
    (read : k.sizeField xs = some (n,tail)) :
    exactList k.sizeField xs = if n = tail.length then some tail else none := by
  by_cases good : n = tail.length <;> simp [exactList,read,good,guard]

end ListHeader

def OfferList.header : OfferList → ListHeader
  | .versions => .versions
  | .groups => .groups

end Quic.OnClientHello.Registered
