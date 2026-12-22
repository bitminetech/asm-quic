import Reference.QuicMessageHash
import Expected.QuicMessageHashLinked

namespace Quic.MessageHash
open Quic.Baseline

abbrev View := Address → BitVec 8

def offset (tls : Address) (i : Nat) := tls + BitVec.ofNat 64 i

def region (tls : Address) (i n : Nat) (p : Address) :=
  ∃ j < n, p = offset tls (i+j)

def collect (m : View) (a : Address) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (m (offset a i))

def payload (m : View) (tls : Address) (n : Nat) := (collect m (tls + 728) n).toByteArray

def Matches (m : View) (tls : Address) (off : Nat) (xs : List UInt8) :=
  ∀ i < xs.length, m (offset tls (off+i)) = xs[i]!.toBitVec

/-- Exact TLS update, including preservation of unused transcript room.
The architecture-specific frame separately covers all non-TLS addresses. -/
structure Effect (before after : View) (tls : Address) (n : Nat) : Prop where
  digest : Matches after tls 616 (hashed (payload before tls n))
  length : Matches after tls 720 lengthWord
  transcript : Matches after tls 728 (replace (payload before tls n))
  other : ∀ p, ¬region tls 616 32 p → ¬region tls 720 44 p →
    (∃ i < 8168, p = offset tls i) → after p = before p

end Quic.MessageHash
