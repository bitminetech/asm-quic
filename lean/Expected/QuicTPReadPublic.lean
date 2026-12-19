import Reference.QuicTPRead

namespace Quic.TPRead
open EthLib.Networking.Quic

structure PublicContext (c d : Context) : Prop where
  server : c.server = d.server
  retried : c.retried = d.retried
  original : c.original.length = d.original.length
  initial : c.initial.length = d.initial.length
  retry : c.retry.length = d.retry.length

/-- Public information about each value besides its length. CID comparisons
    disclose their result. The token and skipped fields disclose no bytes. -/
def publicValue (c : Context) (id : Nat) (v : Wire) : Bool × Wire :=
  match id with
  | 0 => (matchesID c.original v, [])
  | 2 | 12 | 13 => (false, [])
  | 15 => (matchesID c.initial v, [])
  | 16 => (matchesID c.retry v, [])
  | _ => if 16 < id then (false, []) else (false, v)

def selector : Wire → Option Varint.Width
  | [] => none
  | b :: _ => some (Varint.selector b)

/-- Both selectors are public separately. Long and short encodings of
    the same number need not pass through the same decoder instructions. -/
def framing (wire : Wire) :=
  (wire.length, selector wire, ((Varint.decodeList wire).toOption.map fun (tag,xs) =>
    (tag.val,xs.length,selector xs)))

inductive PublicWire (c d : Context) : Wire → Wire → Prop where
  | stop {a b} (header : framing a = framing b) (l : field a = none) (r : field b = none) :
      PublicWire c d a b
  | next {a b id v w xs ys} (header : framing a = framing b)
      (l : field a = some (id,v,xs)) (r : field b = some (id,w,ys))
      (size : v.length = w.length) (value : publicValue c id v = publicValue d id w)
      (tail : PublicWire c d xs ys) : PublicWire c d a b

end Quic.TPRead
