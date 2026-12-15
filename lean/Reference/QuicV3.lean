import Reference.QuicVget

namespace Quic.V3

/-- Read a fixed number of consecutive RFC 9000 integers. ETHLIB decides
    the widths, values, unread suffix and rejection of truncated encodings. -/
def read : Nat → Nat → List UInt8 → Except UInt64 (List (BitVec 64) × Nat)
  | 0, cursor, _ => .ok ([],cursor)
  | k+1, cursor, wire => do
    let (n,v,rest) ← Vget.reference wire
    let (vs,next) ← read k (cursor+n) rest
    pure (BitVec.ofNat 64 v :: vs,next)

def reference (first : Nat) (wire : List UInt8) := read 3 first wire

end Quic.V3
