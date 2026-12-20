import Reference.QuicOnEE
import Expected.QuicTPReadPublic

namespace Quic.OnEE
open TPRead (Wire Context PublicWire)

/-- Extension headers and ALPN are public. Private parameter fields use
    the reader's two-run relation. Uninterpreted extension data may vary. -/
inductive PublicBlock (c d : Context) : Wire → Wire → Prop where
  | stop {a b} (size : a.length = b.length) (head : a.take 4 = b.take 4)
      (l : extension a = none) (r : extension b = none) : PublicBlock c d a b
  | next {a b tag v w xs ys} (l : extension a = some (tag,v,xs))
      (r : extension b = some (tag,w,ys)) (size : v.length = w.length)
      (alpn : tag = 16 → v = w) (tp : tag = 57 → PublicWire c d v w)
      (tail : PublicBlock c d xs ys) : PublicBlock c d a b

inductive PublicMessage (c d : Context) : Wire → Wire → Prop where
  | short {a b} (size : a.length = b.length) (l : word a = none) (r : word b = none) :
      PublicMessage c d a b
  | body {a b n xs ys} (l : word a = some (n,xs)) (r : word b = some (n,ys))
      (size : xs.length = ys.length) (valid : n = xs.length → PublicBlock c d xs ys) :
      PublicMessage c d a b

inductive Stored (c d : Context) : Option Wire → Option Wire → Prop where
  | empty : Stored c d none none
  | both {x y} (same : PublicWire c d x y) : Stored c d (some x) (some y)

def PublicPending (c d : Context) (p q : Pending) :=
  p.negotiated = q.negotiated ∧ Stored c d p.params q.params

inductive Paired {α : Type} (R : α → α → Prop) : Except Nat α → Except Nat α → Prop where
  | rejected (code : Nat) : Paired R (.error code) (.error code)
  | accepted {x y} (same : R x y) : Paired R (.ok x) (.ok y)

end Quic.OnEE
