import Proofs.QuicOnClientHelloScratch

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire)

inductive Matcher where
  | signature
  | alpn
  deriving DecidableEq

namespace Matcher

def tag : Matcher → Nat
  | .signature => 13
  | .alpn => 16

def accepts (payload : Wire) : Matcher → Bool
  | .signature => SigalgsOk.offersP256 payload
  | .alpn => AlpnLibp2p.offersLibp2p payload

def set (q : Offers) : Matcher → Offers
  | .signature => {q with signature := true}
  | .alpn => {q with alpn := true}

def update (k : Matcher) (q : Offers) (payload : Wire) :=
  if k.accepts payload then k.set q else q

def bit : Matcher → Quic.Baseline.Address
  | .signature => 4
  | .alpn => 8

theorem flags (k : Matcher) (q : Offers) :
    indicators (k.set q) = indicators q ||| k.bit := by
  have rotate (x y z : Quic.Baseline.Address) : x ||| (y ||| z) = y ||| (x ||| z) := by
    rw [← BitVec.or_assoc,BitVec.or_comm x y,BitVec.or_assoc]
  have repeated (x y : Quic.Baseline.Address) : x ||| (x ||| y) = x ||| y := by
    rw [← BitVec.or_assoc,BitVec.or_self]
  cases k with
  | signature => cases h : q.signature <;>
      simp [indicators,h,set,bit,BitVec.or_assoc,BitVec.or_comm,rotate,repeated]
  | alpn => cases h : q.alpn <;>
      simp [indicators,h,set,bit,BitVec.or_assoc,BitVec.or_comm,rotate,repeated]

theorem reference (k : Matcher) (q : Offers) (off : Nat) (payload : Wire) :
    offer q k.tag off payload =
      if payload.length ≤ 4080 then some (k.update q payload) else none := by
  cases k <;> by_cases h : payload.length ≤ 4080 <;>
    simp [tag,offer,guard,h,update,accepts,set] <;> split <;> simp_all

end Matcher
end Quic.OnClientHello.Registered
