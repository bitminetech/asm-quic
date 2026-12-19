import Expected.QuicOnCRLayout

namespace Quic.OnCR.Registered
open Quic.HeapAlloc (Bytes)

/-- Numeric values at offsets from the aligned window. Consumers of a
field must separately establish that its entire width is in bounds. -/
def octet (read : Bytes) (i : Nat) := (read i).toNat
def pair (read : Bytes) (i : Nat) := octet read i * 256 + octet read (i+1)

def contextEnd (b : Buffers) (r : Bytes) := b.first + 1 + octet r b.first
def extStart (b : Buffers) (r : Bytes) := contextEnd b r + 2
def extEnd (b : Buffers) (r : Bytes) := extStart b r + pair r (contextEnd b r)

/-- Declared TLS extension boundaries. No extension payload is interpreted
to find the next header. -/
inductive Header (b : Buffers) (r : Bytes) : Nat → Prop
  | first (ctx : b.first < b.stop) (room : extStart b r ≤ b.stop)
      (fits : extEnd b r ≤ b.stop) : Header b r (extStart b r)
  | next {i} (prior : Header b r i) (fits : i + 4 + pair r (i + 2) ≤ extEnd b r) :
      Header b r (i + 4 + pair r (i + 2))

/-- Only lengths, extension types and the signature_algorithms vector are
public within the wire span. The context and other payloads are opaque. -/
def PublicByte (b : Buffers) (r : Bytes) (j : Nat) : Prop :=
  j < b.stop ∧
    (j = b.first ∨
     (contextEnd b r ≤ j ∧ j < extStart b r) ∨
     ∃ i, Header b r i ∧ i + 4 ≤ extEnd b r ∧ i ≤ j ∧
       (j < i + 4 ∨
        (pair r i = 13 ∧ i + 4 + pair r (i+2) ≤ extEnd b r ∧ j < i + 4 + pair r (i+2))))

def SameWire (b : Buffers) (r s : Bytes) : Prop :=
  ∀ j, PublicByte b r j → r j = s j

end Quic.OnCR.Registered
